# -*- coding: utf-8 -*-
"""Contrôles a posteriori de `preuve_P2_quadratures_d3.md`.

AUCUN de ces calculs n'intervient dans la chaîne logique : les Théorèmes Z, W, Lambda, U
et Lambda_corde sont démontrés dans le document. Ce script vérifie seulement que les
constantes décimales imprimées sont correctes, et mesure la qualité des majorants.

Sorties attendues :
  U_A = 2.153541,  U_B = 1.643328,  U = 3.796869  (< 3.80)
  I/kappa exact : 3.376766 (eps->0) ... 3.517422 (eps=1/2)
  ratio max U/seuil = 0.8851  (marge uniforme 11.5 %)
"""
from mpmath import mp, mpf, quad, sqrt as msqrt, beta, log as mlog, binomial, pi

mp.dps = 30
TINY = mpf('1e-40')

B16 = beta(mpf(1)/6, mpf(1)/2)          # 7.2859519
B1223 = beta(mpf(1)/2, mpf(2)/3)        # 2.5871096
B3223 = beta(mpf(3)/2, mpf(2)/3)        # 1.1087612
B5223 = beta(mpf(5)/2, mpf(2)/3)        # 0.7676039
m0 = (mpf(1)/2)*beta(mpf(1)/2, mpf(1)/6)  # 3.6429760
K43 = 7/mpf(4)**(mpf(7)/3)
KC = 2/(3*2**(mpf(1)/3))                # = 0.5291337


# ---------------------------------------------------------------- Théorème Z
def Phi(z):
    """Intégrande radial du Théorème Z."""
    z = mpf(z)
    if z <= mpf(3)/4:
        return msqrt(3)*z**mpf('-0.5') + mpf(1)/2 - 3*4**(-mpf(1)/3)*z**(-mpf(1)/3)
    return mpf(3)/16/z + K43*z**(-mpf(4)/3)


def Ikappa(eps):
    """Valeur exacte de I/kappa (majorant N_A/N_B, quadrature exacte)."""
    eps = mpf(eps); c = 1 - eps
    # substitutions u=sqrt(1-eps z) / sqrt(1-c z) pour lisser les bords
    up = lambda u: (2/eps)*Phi((1-u**2)/eps)/msqrt(1 + c*(1-u**2)/eps)
    um = lambda u: (2/c)*Phi((1-u**2)/c)/msqrt(1 + eps*(1-u**2)/c)
    Ip = quad(lambda z: Phi(z)/msqrt((1+c*z)*(1-eps*z)), [0, mpf(3)/4]) \
        + quad(up, [0, msqrt(1-3*eps/4)])
    Im = quad(lambda z: Phi(z)/msqrt((1-c*z)*(1+eps*z)), [0, mpf(3)/4]) \
        + quad(um, [0, msqrt(1-3*c/4)])
    return Ip + Im


# ------------------------------------------------- Théorème W (zone Omega<=3)
W1 = mlog((msqrt(3)+msqrt(7))/2) + pi/3
W2 = (msqrt(7)-1)/2
W3lo = sum(binomial(4*k, 2*k)/mpf(4)**(2*k)*(mpf(3)/4)**(2*k+mpf(2)/3)/(2*k+mpf(2)/3)
           for k in range(5))
UA = 2*(msqrt(3)*W1 + W2/2 - 3*4**(-mpf(1)/3)*W3lo)

# ------------------------------------------------- Théorème Lambda (zone >=3)
def S2(bet, sgn):
    bet = mpf(bet); k2 = (1-bet**2)/4
    return 2 + sgn*3*bet/4 + msqrt(4 + sgn*3*bet - 9*k2/4)


Lam_log = lambda bet: mlog(16*S2(bet, 1)*S2(bet, -1)/9)
cB = (3 + 7*3**(-mpf(1)/3))/16
UB = cB*mlog(mpf(256)/9)
U = mpf('3.80')

# ------------------------------------------- Théorème Lambda_corde (Delta_G)
def Lam_bd(a):
    a = mpf(a); mu = ((1-a)**mpf('-0.5') - 1 - a/2)/a**2
    return a**(mpf(1)/6)*B1223 + a**(mpf(7)/6)*B3223/2 + mu*a**(mpf(13)/6)*B5223


def Ups(eps):
    eps = mpf(eps)
    return quad(lambda x: abs(x-eps)**(-mpf(1)/3)/msqrt(x*(1-x)),
                [0, eps/2, eps, (1+eps)/2, 1])


# ------------------------------------------------------------ route V1 (<=1/5)
def Ebound(eps):
    eps = mpf(eps); c = 1 - eps; b = msqrt(c)
    return 2*eps**(mpf(5)/6)/(3*c**(mpf(1)/3))*(m0 + b*(m0-3))/(1+b) \
        + (c**mpf('-0.5') - 1)*mpf('0.4469')


seuil1 = lambda e: (3*2**(mpf(1)/3)/2)*(B1223 - (Ebound(e)/mpf(e)**(mpf(5)/6)
                   - mpf(2)/5)*mpf(e)**(mpf(5)/6))/(1-mpf(e))**(mpf(1)/6)
seuil2 = lambda e: (mpf(3)/2)*2**(mpf(1)/3)*(B16 - Lam_bd(e) - Lam_bd(1-mpf(e))) \
                   / (mpf(e)*(1-mpf(e)))**(mpf(1)/6)

if __name__ == '__main__':
    print("Theoreme W  : W1=%.7f  W2=%.7f  W3>=%.7f  U_A=%.6f"
          % (W1, W2, W3lo, UA))
    print("Theoreme L  : Lambda_log(0)=%.6f  Lambda_log(1)=%.6f  ln(256/9)=%.6f"
          % (Lam_log(0), Lam_log(1), mlog(mpf(256)/9)))
    print("              c_B=%.7f  U_B=%.6f" % (cB, UB))
    print("Theoreme U  : U_A+U_B = %.6f   (< 3.80)\n" % (UA+UB))
    print(" eps      I/k exact   route   seuil(*)   U/seuil")
    worst = mpf(0)
    for e in ['1e-6', '0.01', '0.05', '0.1', '0.15', '0.2', '0.25', '0.3',
              '0.35', '0.4', '0.45', '0.5']:
        ee = mpf(e)
        if ee <= mpf('0.2'):
            s, r = seuil1(e), 'V1   '
        else:
            s, r = seuil2(e), 'corde'
        worst = max(worst, U/s)
        print(" %-8s %.6f    %s   %.5f    %.4f" % (e, Ikappa(ee), r, s, U/s))
    print("\n ratio max = %.4f  ->  marge uniforme %.2f %%"
          % (worst, 100*(1-worst)))
    bad1 = sum(1 for i in range(1, 401) if U >= seuil1(mpf(i)/2000))
    bad2 = sum(1 for i in range(200, 501) if U >= seuil2(mpf(i)/1000))
    print(" balayages : V1 sur (0,1/5] -> %d echec(s) ; corde sur [1/5,1/2] -> %d echec(s)"
          % (bad1, bad2))
    print(" DeltaG(1/2) exact = 2^(1/3)B(1/6,1/2)-2^(2/3)B(1/3,1/2) = %.6f"
          % (2**(mpf(1)/3)*B16 - 2**(mpf(2)/3)*beta(mpf(1)/3, mpf(1)/2)))
