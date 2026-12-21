#!/usr/bin/env python3
"""Axiom audit: every theorem in the proofs package must depend only on
Lean's standard axioms (propext, Classical.choice, Quot.sound) or none.
A sorry would appear as sorryAx and native_decide as Lean.ofReduceBool;
both fail. Run after `lake build` in lax/ancient-dna-networks/proofs.
"""
import pathlib, re, subprocess, sys, tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
PROOFS = ROOT / "lax" / "ancient-dna-networks" / "proofs"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

theorems = []
for f in sorted((PROOFS / "Lax678434Proofs").glob("*.lean")):
    text = f.read_text()
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    code = re.sub(r"--.*", "", code)
    assert not re.search(r"\bsorry\b|\bnative_decide\b", code), f.name
    ns = re.search(r"^namespace (\S+)", text, re.M).group(1)
    for m in re.finditer(r"^(?:theorem|lemma) ([^\s:({]+)", text, re.M):
        theorems.append(f"{ns}.{m.group(1)}")

with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as t:
    t.write("import Lax678434Proofs\n" + "".join(f"#print axioms {n}\n" for n in theorems))
    path = t.name
out = subprocess.run(["lake", "env", "lean", path], cwd=PROOFS,
                     capture_output=True, text=True)
text = out.stdout + out.stderr
assert out.returncode == 0, text[-3000:]
uses = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text)
assert len(uses) == len(theorems), (len(uses), len(theorems))
bad = [(n, a) for n, a in uses
       if not {x.strip() for x in a.split(",") if x.strip()} <= ALLOWED]
print(f"theorems {len(theorems)}")
if bad:
    print("NON-STANDARD AXIOMS:", bad)
    sys.exit(1)
print(f"audit: all {len(theorems)} theorems use only {sorted(ALLOWED)} (or none)")
