"""Vérifications d'identités exactes pour le tour V1/V2/V3 (EHP d=3).

Aucun résultat ici n'est une preuve : ces contrôles servent uniquement à
valider les identités algébriques et les constantes explicites utilisées
dans la rédaction analytique.
"""
import numpy as np
import sympy as sp
from mpmath import mp, mpf, quad, sqrt as msqrt, gamma, beta, log as mlog

mp.dps = 30

# ---------------------------------------------------------------- 1. |Pi| = 4|x-eps|
print("=== 1. identite |Pi| = 4|x-eps| (refutation objection critique) ===")
kap = sp.Rational(3, 10)
beta0 = sp.sqrt(1 - 4*kap**2)
b = -beta0
vp, vm = b + 2*sp.I*kap, b - 2*sp.I*kap
phi = sp.symbols('phi', real=True)
lam = sp.exp(sp.I*phi)
Pi = (lam - vp)*(lam - vm)
eps = (1 - beta0)/2
x = sp.cos(phi/2)**2
diff = sp.simplify(sp.Abs(Pi) - 4*sp.Abs(x - eps))
print("  |v+ v-| =", sp.simplify(sp.Abs(vp*vm)), " (doit valoir 1)")
print("  kappa^2 - eps(1-eps) =", sp.simplify(kap**2 - eps*(1-eps)))
for val in [0.3, 1.0, 2.0, 3.0, 5.0]:
    print(f"   phi={val}: |Pi|={complex(Pi.subs(phi, val)).__abs__():.12f}"
          f"  4|x-eps|={float(4*abs(x.subs(phi,val)-eps)):.12f}")
print("  ce que suppose le critique (b=-kappa^2) donnerait eps'=(1-kappa^2)/2 =",
      float((1-kap**2)/2), " vs eps =", float(eps))

# ---------------------------------------------------------------- 2. Lemme psi
print("\n=== 2. Lemme psi :  sqrt(v)[(v-1)^(-1/3)-v^(-1/3)] <= (1/3)(v-1)^(-5/6) ===")
m = sp.symbols('m', positive=True)
poly = m**6 - 3*m**5 + 3*m**3 - 1
print("  factorisation :", sp.factor(poly))
q4 = sp.expand(sp.factor(poly).args[-1] if False else m**4 - m**3 - 3*m**2 - 2*m - 1)
print("  verif (m-1)^2*(m^4-m^3-3m^2-2m-1) - poly =",
      sp.simplify(sp.expand((m-1)**2*q4) - poly))
for v in [1.0001, 1.5, 2.0, 3.0, 10.0, 100.0, 1e4]:
    lhs = np.sqrt(v)*((v-1)**(-1/3) - v**(-1/3))
    rhs = (v-1)**(-5/6)/3
    print(f"   v={v:>9}: lhs={lhs:.10f} rhs={rhs:.10f} ratio={lhs/rhs:.6f}")

# ---------------------------------------------------------------- 3. V1
print("\n=== 3. V1 : E(eps) et son majorant ===")
B = lambda a_, b_: beta(a_, b_)
Bhalf23 = B(mpf(1)/2, mpf(2)/3)
m0 = B(mpf(1)/2, mpf(1)/6)/2          # int_0^1 (1-s^2)^(-5/6) ds
print("  B(1/2,2/3) =", Bhalf23, "   m0 =", m0)

def Nabs(v):
    return abs(v**mpf('-0.33333333333333333333333333') if False else
               (v**(-mpf(1)/3) - abs(v-1)**(-mpf(1)/3))/msqrt(v))

def E_exact(e):
    e = mpf(e)
    f = lambda v: abs((v**(-mpf(1)/3) - abs(v-1)**(-mpf(1)/3))/msqrt(v))*((1-e*v)**mpf('-0.5')-1)
    return quad(f, [mpf(1)/2, 1, 1/e])

def Phi_true(c):
    c = mpf(c)
    return quad(lambda s: (1-s**2)**(-mpf(5)/6)/(1+msqrt(c)*s), [0, 1])

def Phi_bound(c):
    c = mpf(c); b_ = msqrt(c)
    return (m0 + b_*(m0-3))/(1+b_)

kN_bound = msqrt(2)*(mpf(3)/2*(mpf(1)/2)**(mpf(2)/3) - mpf(3)/2*(1-(mpf(1)/2)**(mpf(2)/3)))
kN_true = quad(lambda v: ((1-v)**(-mpf(1)/3)-v**(-mpf(1)/3))/msqrt(v), [mpf(1)/2, 1])
print("  kappa_N exact =", kN_true, " majorant =", kN_bound)

def E_bound(e):
    e = mpf(e); c = 1-e
    I = 2*c**(-mpf(1)/3)*Phi_bound(c)
    return e**(mpf(5)/6)*I/3 + ((1-e)**mpf('-0.5')-1)*kN_bound

print("   eps      E/eps^5/6 (exact)   borne/eps^5/6   Phi_true  Phi_bound")
for e in [1e-6, 0.01, 0.05, 0.10, 0.15, 0.20, 0.25, 0.35, 0.45, 0.5]:
    e = mpf(e)
    print(f"  {float(e):<8.5g} {float(E_exact(e)/e**(mpf(5)/6)):>14.6f} "
          f"{float(E_bound(e)/e**(mpf(5)/6)):>15.6f} "
          f"{float(Phi_true(1-e)):>10.6f} {float(Phi_bound(1-e)):>10.6f}")

# constante admissible C(eps) d'apres le tableau du doc (colonne U et seuil)
tab = {1e-6: 3.855, 0.01: 3.855, 0.06: 3.835, 0.15: 3.804, 0.25: 3.782,
       0.35: 3.770, 0.45: 3.764, 0.50: 3.764}
print("\n  C admissible (d'apres U du tableau) vs C fourni par la borne :")
for e, U in sorted(tab.items()):
    e = mpf(e)
    d = (Bhalf23 - U*(1-e)**(mpf(1)/6)*2/(3*2**(mpf(1)/3)))/e**(mpf(5)/6)
    print(f"   eps={float(e):<7.5g} C_admis={float(d+mpf(2)/5):>8.3f}  "
          f"C_borne={float(E_bound(e)/e**(mpf(5)/6)):>8.3f}")

# monotonie de Delta_G : test du basculement en eps0
print("\n  bascule monotonie Delta_G (Th. I) : besoin Delta_G(eps0) > Umax/1.88988")
def DeltaG_lower(e, C):
    e = mpf(e)
    return 2**(mpf(1)/3)*(Bhalf23*e**(mpf(1)/6) - (C-mpf(2)/5)*e)
for e0 in [0.08, 0.10, 0.12, 0.15, 0.20, 0.25]:
    C = E_bound(e0)/mpf(e0)**(mpf(5)/6)
    need = mpf('3.86')/(mpf(3)/2/2**(mpf(1)/3))
    print(f"   eps0={e0:<5} C={float(C):.3f}  DeltaG_lo={float(DeltaG_lower(e0,C)):.4f} "
          f" seuil={float(need):.4f}  ok={bool(DeltaG_lower(e0,C)>need)}")

# ---------------------------------------------------------------- 4. V2
print("\n=== 4. V2 : parametrisation A = m^2+n^2, n^3-m^3=1 ===")
p, g_ = sp.symbols('p g', positive=True)
xi = (1+p)**sp.Rational(2, 3)
print("  verif xi^6 - xi^3(1+2 g^3) + g^6 = 0 avec g^3=p(1+p) :",
      sp.simplify((xi**6 - xi**3*(1+2*p*(1+p)) + (p*(1+p))**2)))
def data(pval):
    pv = mpf(pval)
    g = (pv*(1+pv))**(mpf(1)/3)
    A = (1+pv)**(mpf(2)/3) + pv**(mpf(2)/3)
    xi_p = ((1+msqrt(1+4*g**3))/2)**(mpf(2)/3)
    return g, A, xi_p + g**2/xi_p
for pv in [0.05, 0.263763, 0.3305, 0.5, 1.0]:
    g, A, Aref = data(pv)
    s = A + g
    print(f"   p={pv:<9} g={float(g):.6f} A={float(A):.9f} (ref {float(Aref):.9f}) "
          f"s={float(s):.6f} s^3-3gs^2={float(s**3-3*g*s**2):.9f}")

print("\n  reduction en w=1/s^3 : q(W)=0.183503-0.625W+0.612373W^2-0.306186W^4")
def F_of_s(s):
    s = mpf(s); g = (s**3-1)/(3*s**2); A = s-g
    return (2*msqrt(3)/msqrt(g) + 1/(4*g**2) - 6/s**2 - 4/msqrt(A)), g
def claim(w):
    w = mpf(w); W = msqrt(w)
    return 1 + mpf(3)/8*W*(1-w)**mpf('-1.5') - msqrt(w*(1-w)) - 2/msqrt(3)*msqrt((1-w)/(2+w))
def qpoly(W):
    W = mpf(W)
    return mpf('0.183503') - mpf('0.625')*W + mpf('0.612373')*W**2 - mpf('0.306186')*W**4
s0 = float(sp.nsolve(sp.Symbol('s')**3 - 3*3**sp.Rational(-1,3)*sp.Symbol('s')**2 - 1,
                     sp.Symbol('s'), 2.3))
print(f"   s0 (g=3^-1/3) = {s0:.8f}   w0 = {1/s0**3:.8f}")
for s in [s0, 2.433922, 3.0, 5.0, 10.0, 50.0]:
    F, g = F_of_s(s); w = 1/mpf(s)**3
    print(f"   s={s:<10.5f} g={float(g):.5f} F={float(F):.6f} claim(w)={float(claim(w)):.6f}"
          f" q(sqrt w)={float(qpoly(msqrt(w))):.6f}")
print("   q(W) sur [0,0.53] :", [f"{float(qpoly(W)):.5f}" for W in [0,0.1,0.2,0.3,0.4,0.5,0.53]])

# ---------------------------------------------------------------- 5. V3
print("\n=== 5. V3 : a_min exact et fonction Xi ===")
def a_min(g):
    g = mpf(g); sig = g**3
    if sig >= mpf(1)/4:
        return 2*g
    q = (1-msqrt(1-4*sig))/2
    return (1-q)**(mpf(2)/3) + q**(mpf(2)/3)
def a_min_lower(g):          # minorant analytique
    g = mpf(g)
    rho = (1-2*g**3)**(mpf(2)/3) if g**3 < mpf(1)/2 else mpf(0)
    cand = [2*g]
    if rho > 0:
        cand.append(rho + g**2/rho)
    return max(cand)
def Xi(g, amin=None):
    g = mpf(g); v = 1+2*g/3; u = g**2*v
    a = a_min(g) if amin is None else amin
    return (mpf(3)/4/g*(1-(1+u)**mpf('-1.5')) - mpf(3)/8*g*v**2
            + mpf(3)/16*g**3*v**3 + mpf(3)/8*a**mpf('-2.5'))
print("    g      a_min      minorant   Xi(a_min)  Xi(minorant)   [cible <= 3/4]")
for g in [0.05, 0.1, 0.2, 0.3, 0.4, 0.5, 0.55, 0.6, 0.63, 0.66, 0.693361]:
    print(f"   {g:<7} {float(a_min(g)):.6f}  {float(a_min_lower(g)):.6f}  "
          f"{float(Xi(g)):.6f}  {float(Xi(g, a_min_lower(g))):.6f}")
gg = np.linspace(1e-3, 3**(-1/3), 4000)
vals = [float(Xi(x)) for x in gg]
valsL = [float(Xi(x, a_min_lower(x))) for x in gg]
print(f"   max Xi(a_min) = {max(vals):.6f} en g={gg[int(np.argmax(vals))]:.4f}")
print(f"   max Xi(minorant) = {max(valsL):.6f} en g={gg[int(np.argmax(valsL))]:.4f}")
