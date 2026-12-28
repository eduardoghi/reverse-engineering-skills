"""Tests for check.py, with the pull requests that it has to let through and to refuse."""
import json
import sys
import unittest

from repositories import MARKETPLACE, PLUGIN, URL, Repositories


class PullRequests(Repositories):
    def pinned(self, sha, **changes):
        source = {"source": "git-subdir", "url": URL, "path": "plugin", "ref": "main", "sha": sha, **changes}
        return {"name": "market", "plugins": [{"name": "plugin", "source": source}]}

    def pull_request(self, marketplace=None, message="change", **files):
        """Leave HEAD at the merge of a branch that changes the marketplace file and whatever else is given."""
        if marketplace is not None:
            text = marketplace if isinstance(marketplace, str) else json.dumps(marketplace, indent=4) + "\n"
            files = {MARKETPLACE: text, **files}
        self.git("checkout", "-q", "-B", "change", "main")
        self.commit(files, message)
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "merge", "change")

    def close(self):
        """Go back to the target branch, as if the pull request had not been merged."""
        self.git("reset", "-q", "--hard", "HEAD^1")

    def assert_passes(self, what="pin", says=""):
        p = self.run_tool("check.py", what)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn(says, p.stdout)

    def assert_refuses(self, says, what="pin"):
        p = self.run_tool("check.py", what)
        self.assertEqual(p.returncode, 1, p.stdout + p.stderr)
        self.assertIn(says, p.stderr)
        self.assertNotIn("Traceback", p.stderr)

    def assert_refuses_other_marketplaces(self):
        blob = self.git("rev-parse", f"HEAD:{MARKETPLACE}")
        for mode, path in (("100644", ".agents/plugins/marketplace.json"), ("120000", ".agents"),
                           ("100644", ".Agents/Plugins/marketplace.json"), ("100644", ".agent\u017f/plugins/marketplace.json"),
                           ("100644", ".cursor-plugin/marketplace.json"), ("100644", ".Claude-Plugin/marketplace.json"),
                           ("100644", ".claude-plugin/Marketplace.json"), ("100644", "CLAUDE~1/marketplace.json"),
                           ("100644", ".claude-plugin/MARKET~1.JSO")):
            with self.subTest(path, mode=mode):
                # Only in the index, because not every system can have these files at the same time, or a link.
                self.git("update-index", "--add", "--cacheinfo", f"{mode},{blob},{path}")
                merge = self.git("commit-tree", "-p", "HEAD", "-p", "HEAD", "-m", "merge", self.git("write-tree"))
                self.git("update-ref", "HEAD", merge)
                for what in ("pin", "tree", "suite"):
                    self.assert_refuses("could name another source", what)
                self.close()


    def move(self, sha, branch="main"):
        self.git("update-ref", "refs/heads/" + branch, sha, cwd=self.dist)

    def publish(self, files, on="candidate"):
        """Publish a commit that release.py didn't write, on top of candidate, or on top of another in a side branch."""
        work = self.dir / "work"
        if not work.exists():
            self.git("clone", "-q", "-c", "core.autocrlf=false", str(self.dist), str(work), cwd=self.dir)
        self.git("fetch", "-q", "origin", cwd=work)
        self.git("checkout", "-q", "--detach", self.git("rev-parse", on, cwd=self.dist), cwd=work)
        sha = self.commit(files, cwd=work)
        self.git("push", "-q", "-f", "origin", "HEAD:refs/heads/candidate" if on == "candidate" else "HEAD:refs/heads/side", cwd=work)
        return sha

    def record(self, **changes):
        release = json.loads(self.published("plugin/bin/native/release.json", "candidate"))
        return {"plugin/bin/native/release.json": json.dumps({**release, **changes})}


class BeforeTheFirstRelease(PullRequests):
    def test_passes_and_says_why(self):
        self.pull_request(**{"README.md": "other\n"})
        self.env["GITHUB_OUTPUT"] = str(self.dir / "output")
        for what in ("pin", "tree", "suite"):
            self.assert_passes(what, "no release to check")
        self.assertEqual((self.dir / "output").read_text(), "release=false\n")

    def test_other_marketplaces(self):
        self.assert_refuses_other_marketplaces()

    def test_start(self):
        sha = self.release("0.2.0", push=False)["sha"]
        self.pull_request(self.pinned(sha), **{"README.md": "changed too\n"})
        self.env["GITHUB_OUTPUT"] = str(self.dir / "output")
        self.assert_passes("pin", "release 0.2.0")
        self.assertEqual((self.dir / "output").read_text(), "release=true\n")
        self.close()
        self.pull_request({**self.pinned(sha), "owner": {}})
        self.assert_refuses("more than the source")
        self.close()
        self.pull_request(self.pinned(sha, url="http://github.com/someone/plugin-dist.git"))
        self.assert_refuses("malformed")

    def test_start_from_the_candidate_branch(self):
        self.pull_request(self.pinned(self.release("0.2.0", push=False)["sha"]))
        self.assert_passes("pin", "release 0.2.0")

    def test_start_with_the_version_already_installed(self):
        self.pull_request(self.pinned(self.release("0.1.0")["sha"]))
        self.assert_refuses("0.1.0 isn't higher than 0.1.0")


class AfterTheFirstRelease(PullRequests):
    """The target branch installs 0.2.0, which main of the release repository has, and 0.3.0 waits in candidate."""

    def setUp(self):
        super().setUp()
        self.first = self.release("0.2.0")
        self.pull_request(self.pinned(self.first["sha"]))
        self.commit({"src/go-inspect/main.txt": "two\n"})
        self.second = self.release("0.3.0", push=False)

    def test_next_release(self):
        self.pull_request(self.pinned(self.second["sha"]))
        self.assert_passes("pin", "release 0.3.0")
        self.env["GIT_DEFAULT_HASH"] = "sha256"  # the default of Git 3
        self.assert_passes("tree", "is what its source commit gives")
        self.assert_passes("suite", "files match SHA256SUMS")

    def test_unrelated_pull_request(self):
        self.pull_request(**{"README.md": "other\n"})
        self.assert_passes("pin", "stays the same")

    def test_marketplace_file_that_a_checkout_changes(self):
        self.pull_request(**{".gitattributes": "marketplace.json working-tree-encoding=UTF-16LE\n",
                             MARKETPLACE: self.git("show", f"HEAD:{MARKETPLACE}").encode("utf-16-le")})
        self.assert_refuses("has other content")
        self.close()
        # The target of the link is the text of the file, so Git shows no difference. Only in the index, as above.
        entry = self.git("ls-files", "-s", MARKETPLACE).split()[1]
        self.git("update-index", "--cacheinfo", f"120000,{entry},{MARKETPLACE}")
        merge = self.git("commit-tree", "-p", "HEAD", "-p", "HEAD", "-m", "merge", self.git("write-tree"))
        self.git("update-ref", "HEAD", merge)
        self.assert_refuses("not a link")

    def test_marketplace_changes(self):
        good = self.pinned(self.second["sha"])
        entry = good["plugins"][0]
        text = json.dumps(good, indent=4) + "\n"
        for name, content, says in (
            ("another directory", self.pinned(self.second["sha"], path="other"), "the source of the plugin has to be"),
            ("another type of source", self.pinned(self.second["sha"], source="url"), "the source of the plugin has to be"),
            ("another repository", self.pinned(self.second["sha"], url="https://github.com/other/plugin-dist.git"), "more than the sha"),
            ("no sha", self.pinned("main"), "malformed"),
            ("a second plugin", {**good, "plugins": [entry, {"name": "other", "source": URL}]}, "one plugin"),
            ("hooks", {**good, "plugins": [{**entry, "hooks": {"SessionStart": []}}]}, "more than the sha"),
            ("servers and the same release", {**self.pinned(self.first["sha"]), "mcpServers": {}}, "more than the sha"),
            ("a repeated key", text.replace('"path"', '"url": "https://example.invalid/x.git",\n"path"'), "repeats a key"),
        ):
            with self.subTest(name):
                self.pull_request(content)
                self.assert_refuses(says)
                self.close()

    def test_leaving_the_releases(self):
        self.pull_request(PLUGIN[MARKETPLACE])
        for what in ("pin", "tree", "suite"):
            self.assert_refuses("stops installing the published releases", what)

    def test_other_files(self):
        self.assert_refuses_other_marketplaces()
        self.pull_request(self.pinned(self.second["sha"]), **{"README.md": "other\n"})
        self.assert_refuses("changes only")

    def test_commits_that_are_no_release(self):
        old_source = json.loads(self.published("plugin/bin/native/release.json", self.first["sha"]))["commit"]
        outside = self.commit({"LICENSE": "other\n"})
        self.git("reset", "-q", "--hard", "HEAD^")
        self.git("checkout", "-q", "-b", "undone")
        undone = self.commit({"src/go-inspect/main.txt": "three\n"})
        self.commit({"src/go-inspect/main.txt": "two\n"})
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "merge", "undone")
        for name, on, files, says in (
            ("in another branch", self.second["sha"], self.record(version="0.4.0"), "isn't in the main or candidate branch"),
            ("old source with a new version", "candidate", self.record(version="0.4.0", commit=old_source), "doesn't come after"),
            ("same version", "candidate", self.record(), "0.3.0 isn't higher than 0.3.0"),
            ("source outside of the target branch", "candidate", self.record(version="0.5.0", commit=outside), "was never the last one"),
            ("source undone in its pull request", "candidate", self.record(version="0.5.0", commit=undone), "was never the last one"),
            ("malformed commit", "candidate", self.record(version="0.5.0", commit="HEAD"), "malformed release.json"),
            ("malformed version", "candidate", self.record(version="0.5.0; id"), "malformed release.json"),
        ):
            with self.subTest(name):
                sha = self.publish(files, on)
                self.pull_request(self.pinned(sha))
                self.assert_refuses(says)
                self.close()
                self.move(self.second["sha"], "candidate")

    def test_tree_that_the_source_does_not_give(self):
        executable = "plugin/bin/native/linux-amd64/go-inspect"
        data = self.published(executable, "candidate")
        for name, files in (("a byte more", {executable: data + b"\0"}),
                            ("a file more", {"plugin/hooks/hooks.json": "{}"}),
                            # This one leaves plugin/ as it was, and changes what a checkout of it writes.
                            ("attributes above the plugin", {".gitattributes": "plugin/** ident\n"})):
            with self.subTest(name):
                self.pull_request(self.pinned(self.publish({**files, **self.record(version="0.4.0")})))
                self.assert_refuses("isn't what its source commit gives", "tree")
                self.close()
                self.move(self.second["sha"], "candidate")

    def test_rewritten_history(self):
        self.git("update-ref", "-d", "refs/heads/main", cwd=self.dist)
        self.pull_request(self.pinned(self.release("0.4.0")["sha"]))
        self.assert_refuses("the release it replaces")

    def test_suite_reads_the_published_files(self):
        sha = self.publish({"plugin/bin/native/linux-amd64/go-inspect": "broken"})
        self.pull_request(self.pinned(sha))
        self.assert_refuses("don't match SHA256SUMS", "suite")
        self.close()
        self.commit({"src/go-inspect/main.txt": "broken\n"})
        self.git("update-ref", "refs/heads/main", self.second["sha"], cwd=self.dist)
        self.pull_request(self.pinned(self.release("0.4.0")["sha"]))
        self.assertNotEqual(self.run_tool("check.py", "suite").returncode, 0)

    @unittest.skipUnless(sys.platform == "linux", "the tools in Rust of a release are built on Linux")
    def test_tools_in_rust(self):
        self.use_tools()
        self.pull_request(self.pinned(self.release("0.4.0")["sha"]))
        self.assert_passes("tree", "is what its source commit gives")
        self.assert_passes("suite", "suite ue-thing ue-thing rust")
        self.close()
        self.commit({"src/ue-thing/main.rs": "broken\n"})
        self.pull_request(self.pinned(self.release("0.5.0")["sha"]))
        self.assertNotEqual(self.run_tool("check.py", "suite").returncode, 0)

    def test_without_a_candidate_branch(self):
        self.pull_request(self.pinned(self.second["sha"]))
        self.move(self.second["sha"])
        self.git("update-ref", "-d", "refs/heads/candidate", cwd=self.dist)
        self.pull_request(self.pinned(self.first["sha"]), "fix: go back\n\nRollback-to: 0.2.0")
        self.assert_passes("pin", "goes back to 0.2.0")

    def test_marketplace_of_the_release_repository(self):
        good = json.loads(self.published(MARKETPLACE, "candidate"))
        entry = good["plugins"][0]
        for name, marketplace in (
            ("another marketplace name", {**good, "name": "other"}),
            ("another plugin name", {**good, "plugins": [{**entry, "name": "other"}]}),
            ("another source", {**good, "plugins": [{**entry, "source": "./"}]}),
            ("a second plugin", {**good, "plugins": [entry, {**entry, "name": "other"}]}),
        ):
            with self.subTest(name):
                sha = self.publish({MARKETPLACE: json.dumps(marketplace), **self.record(version="0.4.0")})
                self.pull_request(self.pinned(sha))
                self.assert_refuses("it has to name")
                self.close()
                self.move(self.second["sha"], "candidate")
        work = self.dir / "work"
        self.git("checkout", "-q", "--detach", self.second["sha"], cwd=work)
        (work / MARKETPLACE).unlink()
        sha = self.commit(self.record(version="0.4.0"), cwd=work)
        self.git("push", "-q", "-f", "origin", "HEAD:refs/heads/candidate", cwd=work)
        self.pull_request(self.pinned(sha))
        self.assert_refuses("has no file")

    def test_main_of_the_release_repository(self):
        next_release = self.pinned(self.second["sha"])
        unchecked = self.publish({"plugin/LICENSE": "other\n"})
        for name, sha in (("moved before the merge", self.second["sha"]), ("something else", unchecked), ("gone", None)):
            with self.subTest(name):
                if sha:
                    self.move(sha)
                else:
                    self.git("update-ref", "-d", "refs/heads/main", cwd=self.dist)
                self.move(self.second["sha"], "candidate")
                self.pull_request(next_release)
                self.assert_refuses("doesn't have a release that was installed from here")
                self.close()

    def test_a_release_that_only_a_branch_of_a_pull_request_installed(self):
        self.git("checkout", "-q", "-b", "undone")
        for sha in (self.second["sha"], self.first["sha"]):
            self.commit({MARKETPLACE: json.dumps(self.pinned(sha), indent=4) + "\n"})
        self.git("checkout", "-q", "main")
        self.git("merge", "-q", "--no-ff", "-m", "merge", "undone")
        self.move(self.second["sha"])
        self.pull_request(self.pinned(self.release("0.4.0", push=False)["sha"]))
        self.assert_refuses("doesn't have a release that was installed from here")

    def test_release_after_going_back(self):
        self.pull_request(self.pinned(self.second["sha"]))
        self.move(self.second["sha"])
        self.pull_request(self.pinned(self.first["sha"]), "fix: go back\n\nRollback-to: 0.2.0")
        self.assert_passes("pin", "goes back to 0.2.0")
        # The commands of "Roll back" in the README.
        clone = self.dir / "clone.git"
        self.git("clone", "-q", "--bare", str(self.dist), str(clone), cwd=self.dir)
        back = self.git("commit-tree", "-p", "main", "-m", "release: back to 0.2.0", self.first["sha"] + "^{tree}", cwd=clone)
        self.git("push", "-q", "origin", back + ":main", cwd=clone)
        self.commit({"src/go-inspect/main.txt": "three\n"})
        third = self.release("0.4.0", push=False)["sha"]
        self.pull_request(self.pinned(third))
        self.assert_passes("pin", "release 0.4.0")
        self.close()
        # Higher than the release right before it, and not than the one that was taken back.
        self.move(back, "candidate")
        sha = self.publish(self.record(version="0.2.5", commit=self.git("rev-parse", "HEAD")))
        self.pull_request(self.pinned(sha))
        self.assert_refuses("0.2.5 isn't higher than 0.3.0")

    def test_release_written_before_going_back(self):
        self.pull_request(self.pinned(self.second["sha"]))
        self.move(self.second["sha"])
        self.commit({"src/go-inspect/main.txt": "three\n"})
        third = self.release("0.4.0", push=False)["sha"]
        self.pull_request(self.pinned(self.first["sha"]), "fix: go back\n\nRollback-to: 0.2.0")
        self.move(self.git("commit-tree", "-p", "main", "-m", "back", self.first["sha"] + "^{tree}", cwd=self.dist))
        self.pull_request(self.pinned(third))
        self.assert_refuses("write the release again")

    def test_tree_of_a_release_that_was_written_to_main(self):
        script = (self.source / "src" / "release" / "release.py").read_text(encoding="utf-8")
        older = script.replace('BRANCH = "candidate"', 'BRANCH = "main"')
        self.assertNotEqual(older, script)
        self.commit({"src/release/release.py": older})
        self.pull_request(self.pinned(self.release("0.4.0", push=False)["sha"]))
        self.assert_passes("tree", "is what its source commit gives")

    def test_rollback(self):
        # Releases are written in another way from now on, which must not matter for one from before.
        script = (self.source / "src" / "release" / "release.py").read_text(encoding="utf-8")
        self.pull_request(self.pinned(self.second["sha"]))
        self.move(self.second["sha"])
        self.commit({"src/release/release.py": script.replace("The installable copy", "An installable copy")})
        self.release("0.4.0", push=False)
        back = self.pinned(self.first["sha"])
        for message in ("fix: go back", "fix: go back\n\nRollback-to: 0.3.0"):
            self.pull_request(back, message)
            self.assert_refuses("this goes back to 0.2.0")
            self.close()
        self.pull_request(back, "fix: go back\n\nRollback-to: 0.2.0")
        self.assert_passes("pin", "goes back to 0.2.0")
        self.assert_passes("tree", "is what its source commit gives")


class Stopping(PullRequests):
    """The release repository has 0.2.0 without a marketplace file, as before the first release. The target branch
    installs 0.3.0, which waits in candidate."""

    # Not the text that the repository started with, so that only the last one before the releases counts.
    BEFORE = json.dumps(json.loads(PLUGIN[MARKETPLACE]), indent=2) + "\n"

    def setUp(self):
        super().setUp()
        self.release("0.2.0")
        work = self.dir / "unlisted"
        self.git("clone", "-q", str(self.dist), str(work), cwd=self.dir)
        self.git("rm", "-q", MARKETPLACE, cwd=work)
        self.git("commit", "-qm", "unlisted", cwd=work)
        self.git("push", "-q", "origin", "HEAD:main", cwd=work)
        self.unlisted = self.git("rev-parse", "main", cwd=self.dist)
        self.commit({MARKETPLACE: self.BEFORE, "src/go-inspect/main.txt": "two\n"})
        self.first = self.release("0.3.0", push=False)
        self.pull_request(self.pinned(self.first["sha"]))
        self.line = f"Stop-releases: {self.first['sha']}"

    def stop(self, message=None, content=BEFORE, **files):
        self.pull_request(content, message or "release: stop\n\n" + self.line, **files)

    def add_to_unlisted_main(self, path, mode):
        """Make main of the release repository the one without a marketplace file with one more name, written only in
        the index, because not every system can have these files."""
        work = self.dir / "unlisted"
        self.git("read-tree", "HEAD", cwd=work)
        self.git("update-index", "--add", "--cacheinfo", f"{mode},{self.git('rev-parse', 'HEAD:README.md', cwd=work)},{path}", cwd=work)
        sha = self.git("commit-tree", "-p", "HEAD", "-m", "other", self.git("write-tree", cwd=work), cwd=work)
        self.git("push", "-q", "-f", "origin", sha + ":refs/heads/main", cwd=work)

    def test_first_release_beside_a_main_that_nobody_installs_from(self):
        self.assert_passes("pin", "release 0.3.0")
        self.move(self.first["sha"])
        self.assert_refuses("doesn't have a release that was installed from here")
        for path, mode in ((".Claude-Plugin/marketplace.json", "100644"), (".claude-plugin/Marketplace.json", "100644"),
                           ("CLAUDE~1/marketplace.json", "100644"), (".agents", "100644"), (".agent\u017f", "120000"),
                           (".cursor-plugin/marketplace.json", "100644"), ("LICENSE", "100644"), ("README.md", "120000")):
            with self.subTest(path, mode=mode):
                self.add_to_unlisted_main(path, mode)
                self.assert_refuses("doesn't have a release that was installed from here")

    def test_stop(self):
        self.env["GITHUB_OUTPUT"] = str(self.dir / "output")
        self.stop()
        self.assert_passes("pin", "stops the releases")
        for what in ("tree", "suite"):
            self.assert_passes(what, "there is no release to check")
        self.assertEqual((self.dir / "output").read_text(), "release=false\n")

    def test_stop_without_the_release_repository(self):
        self.dist.rename(self.dir / "gone")
        self.stop("release: stop")
        self.assert_refuses(f'"{self.line}"')
        self.close()
        self.stop()
        for what, says in (("pin", "stops the releases"), ("tree", "no release to check"), ("suite", "no release to check")):
            self.assert_passes(what, says)

    def test_stop_refused(self):
        repeated = self.BEFORE.replace('"source": "./"', '"source": "./", "source": "./"')
        expected = f'"{self.line}"'
        for name, changes, says in (
            ("no line", {"message": "release: stop"}, expected),
            ("another sha", {"message": f"release: stop\n\nStop-releases: {self.unlisted}"}, expected),
            ("a short sha", {"message": "release: stop\n\n" + self.line[:-30]}, expected),
            ("the version", {"message": "release: stop\n\nStop-releases: 0.3.0"}, expected),
            ("not a line of its own", {"message": "release: " + self.line}, expected),
            ("another file", {"README.md": "other\n"}, "changes only"),
            ("an earlier file", {"content": PLUGIN[MARKETPLACE]}, "the content that it has in"),
            ("another text", {"content": self.BEFORE + "\n"}, "the content that it has in"),
            ("a repeated key", {"content": repeated}, "repeats a key"),
            ("another marketplace file", {".agents/plugins/marketplace.json": "{}"}, "could name another source"),
        ):
            with self.subTest(name):
                self.stop(**changes)
                self.assert_refuses(says)
                self.close()
        with self.subTest("a link"):
            self.stop()
            entry = self.git("ls-files", "-s", MARKETPLACE).split()[1]
            self.git("update-index", "--cacheinfo", f"120000,{entry},{MARKETPLACE}")
            merge = self.git("commit-tree", "-p", "HEAD^1", "-p", "HEAD^2", "-m", "merge", self.git("write-tree"))
            self.git("update-ref", "HEAD", merge)
            self.assert_refuses("not a link")
            self.git("reset", "-q", "--hard", "HEAD^1")
        with self.subTest("a line that was in the target branch"):
            self.commit({"README.md": "other\n"}, "release: stop\n\n" + self.line)
            self.stop("release: stop")
            self.assert_refuses(expected)

    def test_stop_names_the_release_that_is_installed(self):
        self.move(self.first["sha"])
        self.commit({"src/go-inspect/main.txt": "three\n"})
        second = self.release("0.4.0", push=False)["sha"]
        self.pull_request(self.pinned(second))
        self.stop()
        self.assert_refuses(f'"Stop-releases: {second}"')
        self.close()
        self.stop(f"release: stop\n\nStop-releases: {second}")
        self.assert_passes("pin", "stops the releases")

    def test_release_after_stopping(self):
        self.move(self.first["sha"])
        self.stop()
        self.commit({"src/go-inspect/main.txt": "three\n"})
        third = self.release("0.3.1", push=False)["sha"]
        good = self.pinned(third)
        self.env["GITHUB_OUTPUT"] = str(self.dir / "output")
        self.pull_request(good)
        self.assert_passes("pin", "release 0.3.1")
        self.assert_passes("tree", "is what its source commit gives")
        self.assertEqual((self.dir / "output").read_text(), "release=true\n")
        self.close()
        for name, content, files, says in (
            ("another repository", self.pinned(third, url="https://github.com/other/plugin-dist.git"), {}, "the releases come from"),
            ("another file", good, {"README.md": "other\n"}, "changes only"),
            ("more than the source", {**good, "owner": {}}, {}, "more than the source"),
        ):
            with self.subTest(name):
                self.pull_request(content, **files)
                self.assert_refuses(says)
                self.close()
        parentless = self.git("commit-tree", "-m", "release", third + "^{tree}", cwd=self.dist)
        unchecked = self.publish({"plugin/LICENSE": "other\n"})
        for name, sha, main, says in (
            ("no history", parentless, self.first["sha"], "the release it replaces"),
            ("main with something else", third, unchecked, "doesn't have a release that was installed from here"),
            ("main gone", third, None, "doesn't have a release that was installed from here"),
        ):
            with self.subTest(name):
                self.move(sha, "candidate")
                if main:
                    self.move(main)
                else:
                    self.git("update-ref", "-d", "refs/heads/main", cwd=self.dist)
                self.pull_request(self.pinned(sha))
                self.assert_refuses(says)
                self.close()
                self.move(self.first["sha"])
        old_source = json.loads(self.published("plugin/bin/native/release.json", self.unlisted))["commit"]
        for name, record, says in (
            ("same version", {"version": "0.3.0"}, "0.3.0 isn't higher than 0.3.0"),
            ("an earlier source", {"version": "0.3.2", "commit": old_source}, "doesn't come after"),
        ):
            with self.subTest(name):
                self.move(self.first["sha"], "candidate")
                self.pull_request(self.pinned(self.publish(self.record(**record))))
                self.assert_refuses(says)
                self.close()

    def test_stopped_release_again(self):
        self.move(self.first["sha"])
        self.stop()
        self.pull_request(self.pinned(self.first["sha"]))
        self.assert_refuses("this goes back to 0.3.0")
        self.close()
        self.pull_request(self.pinned(self.first["sha"]), "release: again\n\nRollback-to: 0.3.0")
        self.assert_passes("pin", "goes back to 0.3.0")

    def test_release_after_stopping_before_main_moved(self):
        self.stop()
        self.commit({"src/go-inspect/main.txt": "three\n"})
        # The commands of "Stop the releases" in the README.
        clone = self.dir / "clone.git"
        self.git("clone", "-q", "--bare", str(self.dist), str(clone), cwd=self.dir)
        self.git("update-ref", "refs/heads/main", self.first["sha"], cwd=clone)
        third = self.release("0.3.1", dist=clone, push=False)["sha"]
        self.git("push", "-q", "origin", "candidate", cwd=clone)
        self.assertEqual(self.git("rev-parse", "main", cwd=self.dist), self.unlisted)
        self.pull_request(self.pinned(third))
        self.assert_passes("pin", "release 0.3.1")
        self.git("push", "-q", "origin", third + ":main", cwd=clone)
        self.move(self.unlisted)
        self.close()
        # Written on the main that didn't move, it says nothing about the release that was stopped.
        self.pull_request(self.pinned(self.release("0.3.2", push=False)["sha"]))
        self.assert_refuses("the release it replaces")


if __name__ == "__main__":
    unittest.main()
