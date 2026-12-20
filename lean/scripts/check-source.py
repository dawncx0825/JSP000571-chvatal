"""Check the public type against the optional local copy of Formal Conjectures."""
from pathlib import Path
import sys, re, hashlib
root = Path(__file__).resolve().parents[1]
def norm(s):
    return ' '.join(s.split())
def theorem(p):
    body = p.read_text().split('theorem erdos_701 :',1)[1]
    return norm(body.split(':= by',1)[0])
solution = theorem(root / 'Solution.lean')
spec = norm((root / 'Challenge.lean').read_text().split('def Erdos701.Statement : Prop :=',1)[1])
if solution != spec:
    raise SystemExit('Mismatch with frozen proposition')
print('Checked against Challenge.lean')
if len(sys.argv) > 1:
    src = Path(sys.argv[1])
    if solution != theorem(src):
        raise SystemExit('Mismatch with source statement')
    print('Checked against FormalConjectures/ErdosProblems/701.lean (whitespace normalized)')
    print('Upstream file SHA256',hashlib.sha256(src.read_bytes()).hexdigest())
for path in sorted([*root.glob('*.lean'),*(root/'Chvatal').glob('*.lean')]):
    code = re.sub(r'/-.*?-/|--[^\n]*','',path.read_text(),flags=re.S)
    code = re.sub(r'"[^"]*"', "", code)
    match = re.search(r'\b(sorry|admit|native_decide|ofReduceBool|sorryAx|axiom)\b',code)
    if match: raise SystemExit(f'Inspect {path.name} for {match.group(0)}')
print('Source scan passed. The transitive axiom check runs in Audit.lean.')
