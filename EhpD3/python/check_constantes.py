# -*- coding: utf-8 -*-
"""Contrôles a posteriori de `preuve_P2_V2V3_constantes_d3.md`.

Aucun de ces calculs n'entre dans la chaîne logique. On vérifie :
  (a) l'encadrement rationnel de B := B(1/2,2/3) par la série du Lemme B ;
  (b) les trois identités de réduction (6*pi/B, 3B/7, 27B/91) ;
  (c) que les deux routes de (*) restent vraies quand TOUTES les constantes
      transcendantes sont remplacées par leurs bornes rationnelles ;
  (d) la borne uniforme I/kappa <= 3.797 sur une grille fine ;
  (e) V2 (C(w) >= q(sqrt w) > 0) et V3 (Z <= 15/16, Xi <= 93/128).
"""
from fractions import Fraction as Fr

from mpmath import mp, mpf, quad, sqrt as msqrt, beta, log as mlog, binomial, pi

mp.dps = 30

# ------------------------------------------------------------------ (a) Lemme B
def serie_B(kmax):
    """S_kmax = sum_{k<=kmax} c_k / (2^k (k+2/3)) et majorant de queue, en rationnels."""
    c, S = Fr(1), Fr(0)
    for k in range(kmax + 1):
        if k:
            c *= Fr(3 * k - 2, 3 * k)          # c_k = c_{k-1}(k-2/3)/k
        S += c / (Fr(2) ** k * (k + Fr(2, 3)))
    cnext = c * Fr(3 * (kmax + 1) - 2, 3 * (kmax + 1))
    # queue : c_j <= c_{kmax+1}, j+2/3 >= kmax+1+2/3, somme geom. 2^-(kmax+1)*2
    tail = cnext / (kmax + 1 + Fr(2, 3)) * Fr(2) ** (-kmax)
    return S, tail


S8, tail8 = serie_B(8)
C23_LO, C23_HI = Fr(15874010, 10 ** 7), Fr(15874011, 10 ** 7)   # 2^(2/3)
B_LO, B_HI = C23_LO * S8, C23_HI * (S8 + tail8)
PI_LO, PI_HI = Fr(314159, 10 ** 5), Fr(31416, 10 ** 4)
C13_LO, C13_HI = Fr(1259921, 10 ** 6), Fr(1259922, 10 ** 6)     # 2^(1/3)

print("(a) Lemme B :")
print("    S_8   = %s = %.12f" % (S8, float(S8)))
print("    queue <= %s = %.3e   (queue vraie %.3e)"
      % (tail8, float(tail8),
         float(beta(mpf(1) / 2, mpf(2) / 3) / 2 ** (mpf(2) / 3) - mpf(S8.numerator) / S8.denominator)))
print("    B in [%.10f, %.10f]   vrai B = %.10f"
      % (float(B_LO), float(B_HI), float(beta(mpf(1) / 2, mpf(2) / 3))))
print("    2.5870 < B < 2.5872 :", float(B_LO) > 2.5870 and float(B_HI) < 2.5872)

# ------------------------------------------------------------ (b) réductions
B = beta(mpf(1) / 2, mpf(2) / 3)
print("\n(b) identites de reduction (ecarts) :")
print("    B(1/6,1/2) - 6pi/B  = %.2e" % float(beta(mpf(1) / 6, mpf(1) / 2) - 6 * pi / B))
print("    B(3/2,2/3) - 3B/7   = %.2e" % float(beta(mpf(3) / 2, mpf(2) / 3) - 3 * B / 7))
print("    B(5/2,2/3) - 27B/91 = %.2e" % float(beta(mpf(5) / 2, mpf(2) / 3) - 27 * B / 91))
print("    m0 - 3pi/B          = %.2e" % float(beta(mpf(1) / 2, mpf(1) / 6) / 2 - 3 * pi / B))

# --------------------------------------------- (c) les deux routes, en rationnel
blo, bhi = mpf(B_LO.numerator) / B_LO.denominator, mpf(B_HI.numerator) / B_HI.denominator
plo, phi_ = mpf(PI_LO.numerator) / PI_LO.denominator, mpf(PI_HI.numerator) / PI_HI.denominator
c13lo, c13hi = mpf(C13_LO.numerator) / C13_LO.denominator, mpf(C13_HI.numerator) / C13_HI.denominator
m0_hi = 3 * phi_ / blo                     # majorant de m0 = 3pi/B
B16_lo = 6 * plo / bhi                     # minorant de B(1/6,1/2) = 6pi/B
KN = mpf('0.4469')
U = mpf('3.80')


def Ebound(e):
    """majorant V1 de E(eps), avec m0 remplace par son majorant rationnel."""
    c = 1 - e
    b = msqrt(c)
    return 2 * e ** (mpf(5) / 6) / (3 * c ** (mpf(1) / 3)) * (m0_hi + b * (m0_hi - 3)) / (1 + b) \
        + (c ** mpf('-0.5') - 1) * KN


def seuil1(e):
    d = Ebound(e) / e ** (mpf(5) / 6) - mpf(2) / 5
    return (3 * c13lo / 2) * (blo - d * e ** (mpf(5) / 6)) / (1 - e) ** (mpf(1) / 6)


def Lam_bd(a, Bv):
    mu = ((1 - a) ** mpf('-0.5') - 1 - a / 2) / a ** 2
    return a ** (mpf(1) / 6) * Bv + a ** (mpf(7) / 6) * (3 * Bv / 7) / 2 \
        + mu * a ** (mpf(13) / 6) * (27 * Bv / 91)


def seuil2(e):
    return (mpf(3) / 2) * c13lo * (B16_lo - Lam_bd(e, bhi) - Lam_bd(1 - e, bhi)) \
        / (e * (1 - e)) ** (mpf(1) / 6)


print("\n(c) (*) avec constantes rationnelles seulement :")
print("    eps      route   seuil(*)    U/seuil")
worst = mpf(0)
for e in ['1e-6', '0.01', '0.05', '0.1', '0.15', '0.2', '0.25', '0.3', '0.35',
          '0.4', '0.45', '0.5']:
    ee = mpf(e)
    s, r = (seuil1(ee), 'V1   ') if ee <= mpf('0.2') else (seuil2(ee), 'corde')
    worst = max(worst, U / s)
    print("    %-8s %s   %.5f     %.4f" % (e, r, s, U / s))
bad1 = sum(1 for i in range(1, 401) if U >= seuil1(mpf(i) / 2000))
bad2 = sum(1 for i in range(200, 501) if U >= seuil2(mpf(i) / 1000))
print("    ratio max = %.4f (marge %.2f %%) ; echecs : V1 %d, corde %d"
      % (worst, 100 * (1 - worst), bad1, bad2))

# ------------------------------------------------- (d) I/kappa sur grille fine
K43 = 7 / mpf(4) ** (mpf(7) / 3)


def Phi(z):
    if z <= mpf(3) / 4:
        return msqrt(3) * z ** mpf('-0.5') + mpf(1) / 2 - 3 * 4 ** (-mpf(1) / 3) * z ** (-mpf(1) / 3)
    return mpf(3) / 16 / z + K43 * z ** (-mpf(4) / 3)


def Ikappa(e):
    c = 1 - e
    up = lambda u: (2 / e) * Phi((1 - u ** 2) / e) / msqrt(1 + c * (1 - u ** 2) / e)
    um = lambda u: (2 / c) * Phi((1 - u ** 2) / c) / msqrt(1 + e * (1 - u ** 2) / c)
    return (quad(lambda z: Phi(z) / msqrt((1 + c * z) * (1 - e * z)), [0, mpf(3) / 4])
            + quad(up, [0, msqrt(1 - 3 * e / 4)])
            + quad(lambda z: Phi(z) / msqrt((1 - c * z) * (1 + e * z)), [0, mpf(3) / 4])
            + quad(um, [0, msqrt(1 - 3 * c / 4)]))


W1 = mlog((msqrt(3) + msqrt(7)) / 2) + pi / 3
W2 = (msqrt(7) - 1) / 2
W3lo = sum(binomial(4 * k, 2 * k) / mpf(4) ** (2 * k) * (mpf(3) / 4) ** (2 * k + mpf(2) / 3)
           / (2 * k + mpf(2) / 3) for k in range(5))
UA = 2 * (msqrt(3) * W1 + W2 / 2 - 3 * 4 ** (-mpf(1) / 3) * W3lo)
UB = (3 + 7 * 3 ** (-mpf(1) / 3)) / 16 * mlog(mpf(256) / 9)
print("\n(d) U_A=%.6f U_B=%.6f U_A+U_B=%.6f < 3.797" % (UA, UB, UA + UB))
grille = ['1e-8', '1e-6', '1e-4', '0.001', '0.01', '0.02', '0.05', '0.1', '0.15',
          '0.2', '0.25', '0.3', '0.35', '0.4', '0.45', '0.48', '0.5']
mx = mpf(0)
for e in grille:
    val = Ikappa(mpf(e))
    mx = max(mx, val)
    print("    eps=%-8s I/kappa=%.6f" % (e, val))
mx2 = max(Ikappa(mpf(i) / 200) for i in range(1, 101))
print("    max sur grille fine (pas 1/200) = %.6f  <= U_A+U_B : %s"
      % (mx2, mx2 <= UA + UB))

# ------------------------------------------------------------- (e) V2 et V3
print("\n(e) V2 : min_{w<=1/4} [C(w)-q(sqrt w)] et q(1/2)")
Cw = lambda w: 1 + mpf(3) / 8 * msqrt(w) / (1 - w) ** mpf('1.5') - msqrt(w * (1 - w)) \
    - 2 / msqrt(3) * msqrt((1 - w) / (2 + w))
qW = lambda W: (1 - msqrt(mpf(2) / 3)) - mpf(5) / 8 * W + 3 * msqrt(mpf(2) / 3) / 4 * W ** 2 \
    - 3 * msqrt(mpf(2) / 3) / 8 * W ** 4
print("    min (C-q) = %.3e ; q(1/2)=%.6f ; 3*88^2-2*107^2 = %d"
      % (min(Cw(mpf(i) / 4000) - qW(msqrt(mpf(i) / 4000)) for i in range(1, 1001)),
         qW(mpf(1) / 2), 3 * 88 ** 2 - 2 * 107 ** 2))
Z = lambda g: 2 * g + mpf(2) / 3 * g ** 2 - mpf(43) / 36 * g ** 3 - mpf(3) / 2 * g ** 4 \
    - g ** 5 - mpf(2) / 9 * g ** 6
Z5 = lambda g: Z(g) + mpf(2) / 9 * g ** 6
g1 = 3 ** (-mpf(1) / 3)
print("    V3 : max Z5 = %.7f < 15/16 ; max Z = %.7f"
      % (max(Z5(g1 * mpf(i) / 2000) for i in range(1, 2001)),
         max(Z(g1 * mpf(i) / 2000) for i in range(1, 2001))))


def Xi(g):
    v = 1 + 2 * g / 3
    u = g ** 2 * v
    if g ** 3 <= mpf(1) / 4:
        q = (1 - msqrt(1 - 4 * g ** 3)) / 2
        amin = (1 - q) ** (mpf(2) / 3) + q ** (mpf(2) / 3)
    else:
        amin = 2 * g
    return 3 / (4 * g) * (1 - (1 + u) ** mpf('-1.5')) - mpf(3) / 8 * g * v ** 2 \
        + mpf(3) / 16 * g ** 3 * v ** 3 + mpf(3) / 8 * amin ** mpf('-2.5')


print("    max Xi_exact = %.6f <= 93/128 = %.6f <= 3/4"
      % (max(Xi(g1 * mpf(i) / 2000) for i in range(1, 2001)), 93 / mpf(128)))
print("    min a_min sur (0,3^-1/3] = %.6f (>=1 ?)"
      % min((lambda g: (1 - (1 - msqrt(1 - 4 * g ** 3)) / 2) ** (mpf(2) / 3)
             + ((1 - msqrt(1 - 4 * g ** 3)) / 2) ** (mpf(2) / 3) if g ** 3 <= mpf(1) / 4
             else 2 * g)(g1 * mpf(i) / 2000) for i in range(1, 2001)))
