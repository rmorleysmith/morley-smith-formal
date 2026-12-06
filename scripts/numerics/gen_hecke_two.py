"""Generate the Lean proof that Popa-Zagier's element at n = 2 satisfies the period relation."""
import importlib.util, io, contextlib
from fractions import Fraction as F
spec = importlib.util.spec_from_file_location("pz", "pz_witness.py")
pz = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(pz)
mul, canon, S, T = pz.mul, pz.canon, pz.S, pz.T
xi, y = pz.xi, pz.y
Tinf = [((2, 0), (0, 1)), ((1, 0), (0, 2)), ((1, 1), (0, 2))]
def lit(n): return f"({n})" if n < 0 else str(n)
def mm(A): (a, b), (c, d) = A; return f"m {lit(a)} {lit(b)} {lit(c)} {lit(d)} (by norm_num)"
def frac(c):
    c = F(c)
    s = f"{abs(c.numerator)}" if c.denominator == 1 else f"{abs(c.numerator)} / {c.denominator}"
    return ("-" if c < 0 else "") + f"({s} : ℂ)" if c < 0 else f"({s} : ℂ)"
def elt(d):
    return " +\n    ".join(f"{frac(c)} • single ({mm(A)}) 1" for A, c in d.items())
lemmas = []; names = {}
def act_lemma(kind, A, B):
    # kind: 'S' left S, 'T' left T, 'R' right S
    key = (kind, A)
    if key in names: return names[key]
    nm = f"h{kind}{len(names)}"
    names[key] = nm
    if kind == 'S': lhs = f"(S : SL(2, ℤ)) • {mm(A)}"; base = "S_smul_m"
    elif kind == 'T': lhs = f"(T : SL(2, ℤ)) • {mm(A)}"; base = "T_smul_m"
    else: lhs = f"{mm(A)} <• ((S : SL(2, ℤ)) : PSL(2, ℤ))"; base = "m_op_S"
    raw = mul(S, A) if kind == 'S' else (mul(A, S) if kind == 'R' else mul(T, A))
    eqn = "m_eq" if raw == B else "m_eq_neg"
    lemmas.append((nm, lhs, B, base, eqn))
    return nm
out = []
for A in xi: act_lemma('S', A, canon(mul(S, A)))
for A in Tinf: act_lemma('R', A, canon(mul(A, S)))
for A in y: act_lemma('T', A, canon(mul(T, A)))
print("-- xi")
print(elt(xi))
print("-- y")
print(elt(y))
print("-- lemmas")
for nm, lhs, B, base, eqn in lemmas:
    print(f"  have {nm} : {lhs} = {mm(B)} := by\n    rw [{base}]; exact {eqn} (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
print("-- names:", ", ".join(nm for nm, *_ in lemmas))
