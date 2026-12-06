"""dim M⁺_{k−1/2}(Γ₀(8)) = dim J_{k,2} for even k ≤ 20, by exact linear algebra over ℚ.

M_{k−1/2}(Γ₀(8)) (theta multiplier j^{2k−1}, trivial character) has dimension k: f ↦ fθ identifies it
with the forms of M_k(Γ₀(8)) vanishing at the cusp 1/2, where θ has its only zero. The k monomials
θ(z)^a θ(2z)^b, a + b = 2k − 1, b even, lie in it (θ(2z) carries the character (2/·)) and are checked
to be independent, so they are a basis. The plus space is c(D) = 0 unless −D is a square mod 8,
i.e. D ≡ 0, 4, 7 (8). Eichler–Zagier's formula dim J_{k,m} = Σ_{j=0}^{m} (dim M_{k+2j} − ⌈j²/4m⌉), k even,
gives dim J_{k,2} = dim M_k + dim S_{k+2} + dim S_{k+4} [memory, not source-checked].

Calibration for the Lean proof at N = 2 (Siegel/PlusSpaceLevelImage.lean, `hComp_two_S_add`): the
rank lemma fails at N = 2, but the image statement does not. Integers only; nothing is a float.
"""
import sympy as sp

PREC = 400  # well above the Sturm bound k for weight k − 1/2 on Γ₀(8) (index 12)


def theta(m, prec):
    c = [0] * prec
    n = 0
    while m * n * n < prec:
        c[m * n * n] += 1 if n == 0 else 2
        n += 1
    return c


def mul(a, b, prec):
    c = [0] * prec
    for i, x in enumerate(a):
        if x:
            for j in range(prec - i):
                if b[j]:
                    c[i + j] += x * b[j]
    return c


def power(a, e, prec):
    r = [1] + [0] * (prec - 1)
    for _ in range(e):
        r = mul(r, a, prec)
    return r


def dim_M(k):
    if k % 2 or k < 0 or k == 2:
        return 0
    return k // 12 + (0 if k % 12 == 2 else 1)


def dim_S(k):
    return max(dim_M(k) - 1, 0) if k >= 4 else 0


t1, t2 = theta(1, PREC), theta(2, PREC)
for k in range(2, 22, 2):
    basis = [mul(power(t1, 2 * k - 1 - b, PREC), power(t2, b, PREC), PREC) for b in range(0, 2 * k - 1, 2)]
    M = sp.Matrix(basis)
    assert M.rank() == k, k
    bad = [D for D in range(PREC) if D % 8 not in (0, 4, 7)]
    plus = k - M[:, bad].T.rank()
    J = dim_M(k) + dim_S(k + 2) + dim_S(k + 4)
    assert plus == J, (k, plus, J)
    print(f"k = {k:2d}: dim M+_(k-1/2)(Γ0(8)) = {plus} = dim J_(k,2)")
print("all asserts passed")
