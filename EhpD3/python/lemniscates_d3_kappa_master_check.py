"""
Verification of the exact kappa-parametrisation of the critical-points-on-E family (d=3).

Family (real A branch):   p(z) = z^3 + A z + b,  A = 3 kappa^{2/3},  b = -beta0,
beta0 = sqrt(1-4 kappa^2),  kappa in [0,1/2].   Critical values v_+- = b +- 2i kappa,
|v_+-| = 1.

Checks:
  C1  u_k := p'(z_k) are the roots of  u^3 + 3A u^2 - 27 Pi = 0,  Pi = (lam-v_+)(lam-v_-).
  C2  on |lam|=1:  Pi = 2(cos phi + beta0) lam,   |Pi| = 2|cos phi + beta0|.
  C3  S := sum 1/|u_k| is NOT a function of |Pi| alone  (kills F.3 as an identity).
  C4  Cardano/Chebyshev closed form   Sigma = sum_k sqrt(a + 2g cos(psi + 2pi k/3)).
  C5  S = Sigma / (3 |Pi|^{1/3}),  Sigma = sum|x_k|, x^3 - 3 gamma x - 1 = 0, gamma^3 = kappa^2/Pi.
  C6  L(kappa) values; L(0)=L0=2^{1/3}B(1/6,1/2); L(1/2) vs the claimed bound 8.788.
  C7  G(beta0) = int_0^{2pi} |Pi|^{-1/3} dphi = 2^{1/3} B(2/3,1/2)[Phi(eps)+Phi(1-eps)],
      Phi(e)=e^{1/6} 2F1(1/2,1/2;7/6;e), eps=(1-beta0)/2.  Monotonicity of G.
  C8  D := L - G >= 0 (AM-GM), and the budget  D  <  DeltaG := L0 - G.
  C9  convexity of L in kappa  /  of Lambda in sigma = beta0^2.
  C10 quality of the analytic majorant of Sigma - 3.
"""
import numpy as np
from scipy.integrate import quad
from scipy.special import beta as Bfun, hyp2f1, gamma as Gam

np.seterr(all='ignore')

# ---------------------------------------------------------------- family
def A_of(kappa):  return 3.0 * kappa ** (2.0 / 3.0)
def beta0_of(kappa): return np.sqrt(max(0.0, 1.0 - 4.0 * kappa ** 2))

L0 = 2 ** (1 / 3) * Bfun(1 / 6, 1 / 2)

def Pi_of(phi, kappa):
    b0 = beta0_of(kappa)
    return 2.0 * (np.cos(phi) + b0) * np.exp(1j * phi)

def S_cubic(phi, kappa):
    """sum 1/|u_k| via the u-cubic."""
    A = A_of(kappa); Pi = Pi_of(phi, kappa)
    r = np.roots([1.0, 3 * A, 0.0, -27 * Pi])
    return float(np.sum(1.0 / np.abs(r)))

def S_direct(phi, kappa):
    """sum 1/|p'(z_k)| by solving p(z)=lam."""
    A = A_of(kappa); b = -beta0_of(kappa); lam = np.exp(1j * phi)
    z = np.roots([1.0, 0.0, A, b - lam])
    return float(np.sum(1.0 / np.abs(3 * z ** 2 + A)))

def Sigma_roots(zeta):
    """Sigma = sum |x_k|, x^3 - 3 gamma x - 1 = 0, gamma^3 = zeta."""
    g = zeta ** (1 / 3)                      # any cube root: Sigma depends on zeta only
    r = np.roots([1.0, 0.0, -3 * g, -1.0])
    return float(np.sum(np.abs(r)))

def Sigma_cardano(zeta):
    """Sigma = sum_k sqrt(a + 2|gamma| cos(psi + 2 pi k/3)) with Cardano P,Q."""
    sq = np.sqrt(1 - 4 * zeta + 0j)
    P = ((1 + sq) / 2) ** (1 / 3)
    Q = ((1 - sq) / 2) ** (1 / 3)
    a = abs(P) ** 2 + abs(Q) ** 2
    rho = 2 * abs(P * Q)
    psi = np.angle(P * np.conj(Q))
    return float(sum(np.sqrt(max(0.0, a + rho * np.cos(psi + 2 * np.pi * k / 3)))
                     for k in range(3)))

# ---------------------------------------------------------------- integrals
def L_of(kappa, eps=1e-12):
    """L = 2 int_0^pi S dphi with sqrt-substitution at the base point phi_c."""
    b0 = beta0_of(kappa); phic = np.arccos(-b0)
    def f(v, side):
        return 2 * v * S_cubic(phic + side * v * v, kappa)
    I1, _ = quad(f, 0.0, np.sqrt(phic), args=(-1,), limit=400, epsabs=eps, epsrel=eps)
    w = np.pi - phic
    I2 = 0.0
    if w > 0:
        I2, _ = quad(f, 0.0, np.sqrt(w), args=(1,), limit=400, epsabs=eps, epsrel=eps)
    return 2 * (I1 + I2)

def G_quad(kappa):
    b0 = beta0_of(kappa); phic = np.arccos(-b0)
    def f(v, side):
        phi = phic + side * v * v
        return 2 * v * abs(2 * (np.cos(phi) + b0)) ** (-1 / 3)
    I1, _ = quad(f, 0.0, np.sqrt(phic), args=(-1,), limit=400, epsabs=1e-12, epsrel=1e-12)
    w = np.pi - phic; I2 = 0.0
    if w > 0:
        I2, _ = quad(f, 0.0, np.sqrt(w), args=(1,), limit=400, epsabs=1e-12, epsrel=1e-12)
    return 2 * (I1 + I2)

C1const = 2 ** (1 / 3) * Bfun(2 / 3, 1 / 2)
def Phi_h(e):   return e ** (1 / 6) * hyp2f1(0.5, 0.5, 7 / 6, e)
def G_closed(kappa):
    eps = (1 - beta0_of(kappa)) / 2
    return C1const * (Phi_h(eps) + Phi_h(1 - eps))

# ---------------------------------------------------------------- majorant
def Sigma_maj(zeta):
    """explicit analytic majorant of Sigma, sharp to O(g^2) at 0."""
    g = abs(zeta) ** (1 / 3)
    p3 = (1 + np.sqrt(1 + 4 * g ** 3)) / 2
    abar = p3 ** (2 / 3) + g ** 2 / p3 ** (2 / 3)
    alow = max(2 * g, 2 ** (-2 / 3))
    return 3 * np.sqrt(abar) - 3 * g ** 2 / (4 * abar ** 1.5) + 3 * g ** 3 / (8 * alow ** 2.5)

# ================================================================ run
print("L0 = 2^{1/3}B(1/6,1/2) =", repr(L0))
print("also 3 Gamma(1/3)^3/(2pi) =", 3 * Gam(1 / 3) ** 3 / (2 * np.pi))

print("\n--- C1/C2/C5: u-cubic, Pi on the circle, Sigma normalisation")
err1 = err5 = errC = 0.0
rng = np.random.default_rng(0)
for kappa in [0.01, 0.1, 0.3, 0.45, 0.499]:
    for phi in rng.uniform(0.05, np.pi - 0.05, 6):
        s1, s2 = S_cubic(phi, kappa), S_direct(phi, kappa)
        err1 = max(err1, abs(s1 - s2) / s2)
        Pi = Pi_of(phi, kappa); zeta = kappa ** 2 / Pi
        s3 = Sigma_roots(zeta) / (3 * abs(Pi) ** (1 / 3))
        err5 = max(err5, abs(s3 - s2) / s2)
        errC = max(errC, abs(Sigma_cardano(zeta) - Sigma_roots(zeta)))
print(f"  max rel err  cubic vs direct        : {err1:.3e}")
print(f"  max rel err  Sigma/(3|Pi|^(1/3))    : {err5:.3e}")
print(f"  max abs err  Cardano-Chebyshev form : {errC:.3e}")

print("\n--- C3: is S a function of |Pi| alone?  (two phi with same |Pi|, same kappa)")
for kappa in [0.2, 0.45]:
    b0 = beta0_of(kappa); phic = np.arccos(-b0)
    for t in [0.15, 0.4]:
        # cos(phi)+b0 = +t  and  = -t  give the same |Pi|=2t
        c1, c2 = -b0 + t, -b0 - t
        if abs(c1) <= 1 and abs(c2) <= 1:
            p1, p2 = np.arccos(c1), np.arccos(c2)
            print(f"  kappa={kappa}  |Pi|={2*t:.3f}:  S={S_cubic(p1,kappa):.9f}  vs  "
                  f"S={S_cubic(p2,kappa):.9f}   ratio={S_cubic(p1,kappa)/S_cubic(p2,kappa):.6f}")

print("\n--- C6/C7/C8: L, G, D, budget")
print(f"{'kappa':>8} {'beta0':>9} {'L':>12} {'G':>12} {'Gclosed':>12} "
      f"{'D=L-G':>10} {'DeltaG':>10} {'D/DeltaG':>9} {'L0-L':>9}")
ks = [1e-3, 0.005, 0.02, 0.05, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.43,
      0.46, 0.48, 0.49, 0.4999]
rows = []
for k in ks:
    L = L_of(k); G = G_quad(k); Gc = G_closed(k)
    rows.append((k, beta0_of(k), L, G, Gc, L - G, L0 - G, (L - G) / (L0 - G), L0 - L))
    print(f"{k:8.4f} {rows[-1][1]:9.6f} {L:12.7f} {G:12.7f} {Gc:12.7f} "
          f"{L-G:10.6f} {L0-G:10.6f} {(L-G)/(L0-G):9.5f} {L0-L:9.6f}")

print("\n--- C7b: monotonicity of G in beta0 (closed form, fine grid)")
b0s = np.linspace(0, 1, 2001)
Gs = np.array([C1const * (Phi_h((1 - b) / 2) + Phi_h((1 + b) / 2)) for b in b0s])
print("  min forward difference of G :", np.min(np.diff(Gs)), " (>0 means increasing)")
print("  G(0), G(1) =", Gs[0], Gs[-1], " L0 =", L0)
print("  min over eps in (0,1/2) of  DeltaG/eps^{1/6} :",
      min((L0 - C1const * (Phi_h(e) + Phi_h(1 - e))) / e ** (1 / 6)
          for e in np.linspace(1e-6, 0.5, 4000)))

print("\n--- C9: convexity of L in kappa, and of Lambda in sigma=beta0^2")
kk = np.linspace(0.02, 0.4999, 41)
LL = np.array([L_of(k) for k in kk])
h = kk[1] - kk[0]
d2 = (LL[2:] - 2 * LL[1:-1] + LL[:-2]) / h ** 2
print("  kappa grid [0.02,0.5]: min second difference =", d2.min(), "at kappa=", kk[1:-1][d2.argmin()])
print("  sign pattern (last 12):", np.sign(d2[-12:]).astype(int))
ss = np.linspace(0.02, 0.98, 41)                     # sigma = beta0^2
kks = 0.5 * np.sqrt(1 - ss)
LS = np.array([L_of(k) for k in kks])
hs = ss[1] - ss[0]
d2s = (LS[2:] - 2 * LS[1:-1] + LS[:-2]) / hs ** 2
print("  sigma grid: min second difference =", d2s.min(), " max =", d2s.max())
print("  Lambda increasing? min diff =", np.min(np.diff(LS)))

print("\n--- C10: quality of the analytic majorant of Sigma")
print(f"{'g':>8} {'Sigma_max(exact)':>17} {'majorant':>12} {'ratio':>8}")
for g in [0.05, 0.2, 0.5, 1.0, 2.0, 5.0]:
    ex = max(Sigma_roots(g ** 3 * np.exp(1j * t)) for t in np.linspace(0, 2 * np.pi, 721))
    mj = Sigma_maj(g ** 3)
    print(f"{g:8.3f} {ex:17.8f} {mj:12.8f} {mj/ex:8.5f}")

print("\n--- C10b: resulting majorant of D vs DeltaG")
def Dbar(kappa):
    b0 = beta0_of(kappa); phic = np.arccos(-b0)
    def f(v, side):
        phi = phic + side * v * v
        Pi = Pi_of(phi, kappa); zeta = kappa ** 2 / Pi
        return 2 * v * (Sigma_maj(zeta) - 3) / (3 * abs(Pi) ** (1 / 3))
    I1, _ = quad(f, 0, np.sqrt(phic), args=(-1,), limit=400, epsabs=1e-11, epsrel=1e-11)
    w = np.pi - phic; I2 = 0.0
    if w > 0:
        I2, _ = quad(f, 0, np.sqrt(w), args=(1,), limit=400, epsabs=1e-11, epsrel=1e-11)
    return 2 * (I1 + I2)
print(f"{'kappa':>8} {'D':>10} {'Dbar':>10} {'DeltaG':>10} {'Dbar/DeltaG':>12}")
for k in [1e-3, 0.01, 0.05, 0.1, 0.2, 0.3, 0.4, 0.45, 0.4999]:
    D = L_of(k) - G_quad(k); Db = Dbar(k); dG = L0 - G_quad(k)
    print(f"{k:8.4f} {D:10.6f} {Db:10.6f} {dG:10.6f} {Db/dG:12.5f}")
