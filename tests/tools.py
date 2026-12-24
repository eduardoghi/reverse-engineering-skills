"""Where the tests find the Python code of a tool."""
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def python_tool(name):
    """The Python code of a tool, which leaves bin/ when the launcher of the executable takes its place."""
    moved = ROOT / "src" / name / "reference" / name
    return str(moved if moved.is_file() else ROOT / "bin" / name)
