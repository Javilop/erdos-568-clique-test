#!/usr/bin/env python3
"""Replay source, audit axiom sets and reject altered public statements."""
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
env = dict(os.environ, LEAN_NUM_THREADS="1")
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = set("""two_edges potential_insert submodular failed_restriction
charge_sum discharging last_vertex ordering density_positive ordering_of_density
common_neighbour witness general_scales bipartite_scales concrete_bipartite_scales""".split())


def lean(tmp, name, build=False):
    if sys.platform == "darwin" and sp.check_output(
        ["sysctl", "-n", "kern.memorystatus_vm_pressure_level"], text=True
    ).strip() != "1":
        raise SystemExit("Paused at elevated macOS memory pressure.")
    command = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
    if build:
        command += ["-o", name + ".olean"]
    return sp.run(command + [name + ".lean"], cwd=tmp, env=env, timeout=300,
                  text=True, stdout=sp.PIPE, stderr=sp.STDOUT)


def audit(tmp):
    for name in ("Ordering", "Scales", "Audit"):
        shutil.copyfile(ROOT / (name + ".lean"), tmp / (name + ".lean"))
        result = lean(tmp, name, name != "Audit")
        print(result.stdout, end="")
        if result.returncode:
            raise SystemExit(f"{name} failed to elaborate")
    rows = re.findall(r"'CliqueTest\.([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
    if {n for n, _ in rows} != expected or len(rows) != len(expected):
        raise SystemExit("Axiom reports missing or repeated")
    if any(not set(s.split(", ")) <= allowed for _, s in rows):
        raise SystemExit("Unexpected axioms")
    print(f"PASS {len(rows)} axiom reports")

    source = (tmp / "Audit.lean").read_text(encoding="utf-8").split("#print")[0]
    changes = [
        ("then 3 else 1", "then 2 else 1"),
        ("+ 5 ≤", "+ 4 ≤"),
        (".card ≤ 1 :=", ".card ≤ 0 :="),
        ("2 * potential", "3 * potential"),
        ("k : 0 < 1 - r", "k : 0 ≤ 1 - r"),
        ("TwoSteps (167 / 500)", "TwoSteps (175 / 500)"),
        ("ThreeSteps (167 / 500)", "ThreeSteps (175 / 500)"),
    ]
    blocks = source.split("\nexample ")
    if len(blocks) != len(changes):
        raise SystemExit("Unexpected number of target statements")
    bounds = []
    line = 1
    for i, (old, new) in enumerate(changes):
        if blocks[i].count(old) != 1:
            raise SystemExit(f"Control anchor missing or ambiguous: {old}")
        blocks[i] = blocks[i].replace(old, new)
        end = line + blocks[i].count("\n")
        bounds.append((line, end))
        line = end + 1
    altered = "\nexample ".join(blocks)
    (tmp / "Altered.lean").write_text(altered, encoding="utf-8")
    result = lean(tmp, "Altered")
    errors = re.findall(r"^Altered\.lean:(\d+):\d+: error: (?:Application )?[Tt]ype mismatch\b",
                        result.stdout, re.M)
    if "--show-controls" in sys.argv:
        print(result.stdout)
    if (not result.returncode or len(errors) != len(bounds) or
            result.stdout.count(": error:") != len(bounds) or
            any(not any(a <= int(i) <= b for i in errors) for a, b in bounds)):
        print(result.stdout)
        raise SystemExit("A mutation did not trigger a rejection in its own declaration")
    print("PASS 7 altered declarations rejected")


def main():
    version = sp.check_output(["lean", "--version"], env=env, text=True).strip()
    if "version 4.36.0," not in version:
        raise SystemExit("Lean 4.36.0 is required")
    print(version)
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    with tempfile.TemporaryDirectory(prefix="clique-test-") as dirname:
        tmp = Path(dirname)
        env["LEAN_PATH"] = os.pathsep.join([str(tmp)] + paths)
        audit(tmp)
    sp.run([sys.executable, "-B", str(ROOT / "small_cases.py")], check=True)


if __name__ == "__main__":
    main()
