"""
Two final checks.

(1) BRANCH COLLAPSE.  For w^3=1,  p_{Aw}(z) = p_A(w z), so the "complex A branches" of the
    critical-points-on-E family are rotations of the real one by a cube root of unity:
    identical lemniscate, identical length.  (112 real x 3 = 336 = the project's branch count.)

(2) The uniform target constant.  With  Omega = |Pi|/kappa^2,  N(Omega) = Sigma_maj(Omega^{-1/3})-3,
        Dbar = (2/(3 kappa^{2/3})) * int_0^pi N(Omega)/Omega^{1/3} dphi = (2/3) Q(kappa) kappa^{1/3},
        DeltaG >= 2.8086 eps^{1/6} >= 2.8086 kappa^{1/3},
    so  Dbar < DeltaG  is implied by the kappa-free inequality   Q(kappa) <= 3*2.8086/2 = 4.2130.
"""
import numpy as np
from scipy.integrate import quad
from scipy.special import beta as Bfun, hyp2f1

np.seterr(all='ignore')
L0 = 2 ** (1 / 3) * Bfun(1 / 6, 1 / 2)
C1 = 2 ** (1 / 3) * Bfun(2 / 3, 1 / 2)
W3 = 2 * np.pi / 3
def b0_of(k): return np.sqrt(max(0.0, 1 - 4 * k * k))

# ---------------------------------------------------------------- (1)
print("=== branch collapse:  A -> A*exp(2i pi/3) is a rotation of the lemniscate")
def S_direct(phi, A, b):
    lam = np.exp(1j * phi)
    z = np.roots([1.0, 0.0, A, b - lam])
    return float(np.sum(1.0 / np.abs(3 * z ** 2 + A)))
def L_direct(A, b):
    """crude but branch-agnostic: quad on the 3 sqrt-charts around the two base angles."""
    # base angles: |Pi|=0  <=>  lam = v_+ or v_-
    u = np.sqrt(-4 * A ** 3 / 27 + 0j)
    vs = [b + u, b - u]
    ang = sorted(np.angle(v) % (2 * np.pi) for v in vs)
    pts = ang + [ang[0] + 2 * np.pi]
    tot = 0.0
    for i in range(2):
        a, c = pts[i], pts[i + 1]
        h = (c - a) / 2
        for side, base in ((+1, a), (-1, c)):
            v, _ = quad(lambda t: 2 * t * S_direct(base + side * t * t, A, b),
                        0, np.sqrt(h), limit=400, epsabs=1e-10, epsrel=1e-10)
            tot += v
    return tot
for k in [0.1, 0.3, 0.45]:
    A = 3 * k ** (2 / 3); b = -b0_of(k)
    vals = [L_direct(A * np.exp(2j * np.pi * j / 3), b) for j in range(3)]
    print(f"  kappa={k}:  L(real)={vals[0]:.10f}  L(w)={vals[1]:.10f}  L(w^2)={vals[2]:.10f}"
          f"   spread={max(vals)-min(vals):.2e}")

# ---------------------------------------------------------------- (2)
def Sigma_maj_from_Omega(Om):
    g = Om ** (-1 / 3)
    if g > 1e20: return 3 * np.sqrt(2 * g)
    p3 = (1 + np.sqrt(1 + 4 * g ** 3)) / 2
    ab = p3 ** (2 / 3) + g * g / p3 ** (2 / 3)
    al = max(2 * g, 2 ** (-2 / 3))
    return 3 * np.sqrt(ab) - 3 * g * g / (4 * ab ** 1.5) + 3 * g ** 3 / (8 * al ** 2.5)

def Q_of(k):
    phic = np.arccos(-b0_of(k)); tot = 0.0
    def f(d):
        cpb = -2.0 * np.sin(phic + d / 2) * np.sin(d / 2)
        Om = 2 * abs(cpb) / k ** 2
        return (Sigma_maj_from_Omega(Om) - 3) / Om ** (1 / 3)
    for side, w in ((-1.0, phic), (+1.0, np.pi - phic)):
        if w <= 0: continue
        v, _ = quad(lambda t: 2 * t * f(side * t * t), 0, np.sqrt(w),
                    limit=500, epsabs=1e-12, epsrel=1e-12)
        tot += v
    return tot / k

print("\n=== Q(kappa) = (1/kappa) int_0^pi N(Omega)/Omega^{1/3} dphi   (target: <= 4.2130)")
ks = np.concatenate([np.logspace(-6, -1.2, 20), np.linspace(0.07, 0.49999, 30)])
Qs = np.array([Q_of(k) for k in ks])
for k, q in list(zip(ks, Qs))[::4]:
    print(f"  kappa={k:10.6f}   Q={q:.7f}")
print(f"\n  sup Q over the grid = {Qs.max():.6f} at kappa={ks[Qs.argmax()]:.6f}")
print(f"  inf Q               = {Qs.min():.6f}")
print(f"  target              = {3*2.808678612/2:.6f}   ->  slack = "
      f"{(3*2.808678612/2)/Qs.max()-1:.2%}")

# sharper: keep eps^{1/6} instead of kappa^{1/3}
def Phi_h(e): return e ** (1 / 6) * hyp2f1(0.5, 0.5, 7 / 6, e)
print("\n=== same test with the exact DeltaG (no eps->kappa loss)")
worst = 0.0
for k in np.linspace(0.001, 0.49999, 60):
    e = (1 - b0_of(k)) / 2
    dG = L0 - C1 * (Phi_h(e) + Phi_h(1 - e))
    ratio = (2 / 3) * Q_of(k) * k ** (1 / 3) / dG
    worst = max(worst, ratio)
print(f"  max Dbar/DeltaG = {worst:.6f}")
