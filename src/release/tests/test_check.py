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
        sha = self.release("0.2.0")["sha"]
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

    def test_start_with_the_version_already_installed(self):
        self.pull_request(self.pinned(self.release("0.1.0")["sha"]))
        self.assert_refuses("0.1.0 isn't higher than 0.1.0")


class AfterTheFirstRelease(PullRequests):
    """The target branch installs 0.2.0, and 0.3.0 is published and not installed yet."""

    def setUp(self):
        super().setUp()
        self.first = self.release("0.2.0")
        self.pull_request(self.pinned(self.first["sha"]))
        self.commit({"src/go-inspect/main.txt": "two\n"})
        self.second = self.release("0.3.0")

    def publish(self, files, on="main"):
        """Publish a commit that release.py didn't write, on top of another."""
        work = self.dir / "work"
        if not work.exists():
            self.git("clone", "-q", "-c", "core.autocrlf=false", str(self.dist), str(work), cwd=self.dir)
        self.git("checkout", "-q", "--detach", self.git("rev-parse", on, cwd=self.dist), cwd=work)
        sha = self.commit(files, cwd=work)
        self.git("push", "-q", "-f", "origin", "HEAD:refs/heads/main" if on == "main" else "HEAD:refs/heads/side", cwd=work)
        return sha

    def record(self, **changes):
        return {"plugin/bin/native/release.json": json.dumps({**json.loads(self.published("plugin/bin/native/release.json")), **changes})}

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
            ("not in the main branch", self.second["sha"], self.record(version="0.4.0"), "isn't in the main branch"),
            ("old source with a new version", "main", self.record(version="0.4.0", commit=old_source), "doesn't come after"),
            ("same version", "main", self.record(), "0.3.0 isn't higher than 0.3.0"),
            ("source outside of the target branch", "main", self.record(version="0.5.0", commit=outside), "was never the last one"),
            ("source undone in its pull request", "main", self.record(version="0.5.0", commit=undone), "was never the last one"),
            ("malformed commit", "main", self.record(version="0.5.0", commit="HEAD"), "malformed release.json"),
            ("malformed version", "main", self.record(version="0.5.0; id"), "malformed release.json"),
        ):
            with self.subTest(name):
                sha = self.publish(files, on)
                self.pull_request(self.pinned(sha))
                self.assert_refuses(says)
                self.close()
                self.git("update-ref", "refs/heads/main", self.second["sha"], cwd=self.dist)

    def test_tree_that_the_source_does_not_give(self):
        executable = "plugin/bin/native/linux-amd64/go-inspect"
        for name, files in (("a byte more", {executable: self.published(executable) + b"\0"}),
                            ("a file more", {"plugin/hooks/hooks.json": "{}"}),
                            # This one leaves plugin/ as it was, and changes what a checkout of it writes.
                            ("attributes above the plugin", {".gitattributes": "plugin/** ident\n"})):
            with self.subTest(name):
                self.pull_request(self.pinned(self.publish({**files, **self.record(version="0.4.0")})))
                self.assert_refuses("isn't what its source commit gives", "tree")
                self.close()
                self.git("update-ref", "refs/heads/main", self.second["sha"], cwd=self.dist)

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
        self.commit({"src/release/release.py": script.replace("The installable copy", "An installable copy")})
        self.release("0.4.0")
        back = self.pinned(self.first["sha"])
        for message in ("fix: go back", "fix: go back\n\nRollback-to: 0.3.0"):
            self.pull_request(back, message)
            self.assert_refuses("this goes back to 0.2.0")
            self.close()
        self.pull_request(back, "fix: go back\n\nRollback-to: 0.2.0")
        self.assert_passes("pin", "goes back to 0.2.0")
        self.assert_passes("tree", "is what its source commit gives")


if __name__ == "__main__":
    unittest.main()
