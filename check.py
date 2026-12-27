"""Run from the repository root using 'lake env python check.py' (Python 3.9+)."""
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


def main():
    base = Path(__file__).resolve().parent
    src = base / "Growth.lean"
    s = src.read_text(encoding="utf-8")
    forbidden = r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|run_tac)\b"
    if re.search(forbidden, s):
        raise SystemExit("Found an unexpected declaration or tactic.")
    names = re.findall(r"^#print axioms (\S+)$", s, flags=re.M)
    if len(set(names)) != 47 or len(names) != 47:
        raise SystemExit("Unexpected number of audit commands.")
    expected = [f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for name in names]
    if (base / "audit.txt").read_text(encoding="utf-8").splitlines() != expected:
        raise SystemExit("Stored audit differs from the expected list.")
    version = subprocess.check_output(["lean", "--version"], text=True)
    print(version.strip(), flush=True)
    if "version 4.31.0," not in version:
        raise SystemExit("This project uses Lean 4.31.0.")
    paths = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep)
             if p]
    with tempfile.TemporaryDirectory(prefix="growth-") as work:
        shutil.copyfile(src, Path(work) / src.name)
        shutil.copyfile(base / "lean-toolchain", Path(work) / "lean-toolchain")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([work] + paths))
        print("Elaborating Growth.lean from source ...", flush=True)
        proc = subprocess.run(["lean", "--trust=0", "-DwarningAsError=true",
                               "-j", "6", "-s", "65536", "-o", "Growth.olean", src.name],
                              cwd=work, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True, encoding="utf-8")
        print(proc.stdout, end="", flush=True)
        proc.check_returncode()
        if sorted(proc.stdout.splitlines()) != sorted(expected):
            raise SystemExit("Unexpected axiom report.")
        print("Replaying the declarations of Growth against the imports ...", flush=True)
        subprocess.run(["leanchecker", "--verbose", "Growth"], cwd=work,
                       env=env, check=True)
    print("PASS. Source check, 47 axiom reports and module replay.")


if __name__ == "__main__":
    main()
