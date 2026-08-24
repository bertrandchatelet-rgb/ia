# Erdős–Herzog–Piranian conjecture — proof for $d=3$

**Author:** Bertrand Chatelet

---

## Status of this document (read first)

This text is a **demonstrative write-up** of a retained analytic chain for the
**critical-on-$E$ family** in degree $d=3$, **conditional** on a domain reduction
**cited from the literature** (Part I: Eremenko–Hayman; Tao, Prop. 1.2,
[arXiv:2512.12455](https://arxiv.org/abs/2512.12455)). It is **not** an unconditional,
self-contained proof of EHP for every monic cubic from first principles.

| Layer | Role in this document |
|-------|------------------------|
| **Cited** | Domain reduction (Part I) — Tao Prop. 1.2 / EH99, valid for **all** $n\ge1$ including $n=3$ (no hidden large-$n$ restriction); used, not re-proved |
| **Retained analytic chain** | Parts **II–VII**: $L_0$, $L=G+D$, $(\star)$, V1–V3, quadratures, rational constants. Closure of $(\star)$ on $(0,\frac12]$ uses **Route 1** on $(0,\frac15]$ and **Route 2 (chord)** on $(\frac15,\frac12]$. |
| **A posteriori only** | Python scripts (Appendix A), floating-point checks, grid sweeps — **outside** the logical chain |
| **Machine-checked fragment** | Lean (Appendix B) checks **Route 1** fully, plus a **Route-2 fragment** without Lean holes in `DeltaRoute2`/`Chord`/`Lambda`/`Gap`: algebraic chord core; chord lemma `(1-x)^{-1/2}≤1+x/2+μ(a)x²`; `Λ`/`Λ♯` and Beta recurrence `Beta32`/`Beta52`; change-of-variables for incomplete Beta slices; uniform `gap≥41/25⇒19/5<thr₂`; unconditional `gapFlat B16 (1/5)≥41/25`. Remaining: discharge integrability so `Λ≤Λ♯` is unconditional, widen `DomainReductionD3.window`, wire into `ehp_d3`. Global `ehp_d3` remains under axiom `DomainReductionD3`. |
| **Last local Lean check** | **2026-08-22:** `lake build LeanEhpD3` green; no `sorry`/`admit` in sources; `Conjecture.olean` present; `scripts/verify_ehp_d3_lean.sh` passed (lite native exe may `SKIP` on linker issues — not part of the proof certificate). |

**Honest claim.** Under the cited domain reduction (Part I checklist), the retained
analytic chain aims to prove $\ell(E(p))\le L_0$ for every normalized critical-on-$E$
cubic on the full window $\kappa\in(0,\frac12]$. This is **not** an unconditional proof
for all monic cubics, and a green Lean build does **not** certify Route 2.

---

## Table of contents

| Part | Content |
|------|---------|
| **0** | Summary, plan, notation |
| **I** | Domain reduction (**citation**) |
| **II** | Closed form of $L_0$ |
| **III** | Splitting $L=G+D$, Cardano, collapse of branches |
| **IV** | Chain of upper bounds and $(\star)$ |
| **V** | Preparatory V1–V3 (definitive in VII) |
| **VI** | Quadratures (Th. Z, W, $\Lambda$, U) |
| **VII** | Definitive V2, V3, rational constants, closure |
| **Appendix A** | Supporting Python scripts (a posteriori) |
| **Appendix B** | Lean 4 formalization and verification |
| **Appendix C** | Public repository |

---

# Part 0 — Summary and plan

## Statement

Let $p\in\mathbb C[z]$ be monic of degree $d$, and

$$
E(p)=\bigl\{z\in\mathbb C:\lvert p(z)\rvert=1\bigr\}.
$$

Denote by $\ell(E(p))$ the Euclidean length of this curve.

**Conjecture (EHP).** For every $d\ge 1$,
$$
\ell\bigl(E(p)\bigr)\ \le\ \ell\bigl(E(z^d-1)\bigr),
$$
with equality (up to rotation and translation) only for $p(z)=z^d-1$.

| $d$ | Status |
|-----|--------|
| $1$ | trivial |
| $2$ | proved (Eremenko–Hayman) |
| all sufficiently large $n$ | preprint (Tao, arXiv:2512.12455) — asymptotic; unused here |
| **$3$** | this document: family inequality via Parts III–VII, **under cited reduction** (Part I) |

Set
$$
L_0:=\ell\bigl(E(z^3-1)\bigr)
=2\pi\,\frac{\Gamma(1/3)}{\Gamma(2/3)^2}
=\frac{3\,\Gamma(1/3)^3}{2\pi}
=9.179724222343157\ldots
$$
(The two closed forms are equivalent via $\Gamma(1/3)\Gamma(2/3)=2\pi/\sqrt3$; see Theorem 3.)

> **Main theorem (conditional).** 
> Let $p$ be monic of degree $3$. **Assuming** the domain reduction of Part I,
> $\ell\bigl(E(p)\bigr)\le L_0$, with equality (up to rotation/translation) iff $p(z)=z^3-1$.

> **Theorem (critical-on-$E$ family — retained target).** 
> For every normalized $p(z)=z^3+Az+b$, $b\le 0$, with critical points on $E(p)$,
> the retained chain (Parts III–VII) aims to prove $\ell(E(p))<L_0$ if
> $p\not\equiv z^3-1$ (up to rotation), and $\ell(E(z^3-1))=L_0$.

## Retained proof plan (logical spine)

| Step | Part | Status |
|------|------|--------|
| Domain reduction | **I** | **cited** |
| Identities for $L_0$ (used later) | **II** §1–3 | proved |
| Closed form of $L_0$ | **II** | retained |
| $L=G+D$, Cardano, Theorem F | **III** | retained |
| $(\star)$, $\Delta'$, upper bounds $\mathcal N$ | **IV** | retained |
| V1 | **V** | retained |
| Quadratures, $\mathcal I/\kappa\le 3{,}797$ | **VI** | retained |
| V2, V3, rational constants, closure | **VII** | retained |

## Notation (fixed for the retained chain)

- **$L_0$** — length $\ell\bigl(E(z^3-1)\bigr)$.

- **$\kappa\in(0,\frac12]$** — family parameter. On the real branch:
  $b=-\sqrt{1-4\kappa^2}$ and $A=3\kappa^{2/3}$.

- **$\beta_0=\sqrt{1-4\kappa^2}$** — equals $|b|$ on that branch.

- **$\varepsilon=(1-\beta_0)/2$** — equivalently $1-k$ with $k=(1+\beta_0)/2$.
  Relation: $\kappa^2=\varepsilon(1-\varepsilon)$.

- **$G$** — main length contribution (hypergeometric / Cardano).

- **$D$** — defect $L-G$ in Part III.

- **$\Delta_G$** — gap $L_0-G$, used in $(\star)$.

- **$\Pi$, $\Sigma$, $g=|\zeta|^{1/3}$** — Cardano quantities (Part III).

- **$\Omega=|\Pi|/\kappa^2$** — chart variable for $(\star)$.

- **Theorem F** — collapse-of-branches statement in Part III.

## Preliminary lemmas (retained chain)

> **Lemma.** $\kappa^2=\varepsilon(1-\varepsilon)$ with $\varepsilon=\frac{1-\beta_0}{2}$, $\beta_0=\sqrt{1-4\kappa^2}$.

> **Lemma.** $|\Pi|=4|x-\varepsilon|$ for $x=\cos^2\frac\phi2$, and $d\phi=\frac{dx}{\sqrt{x(1-x)}}$.

> **Lemma.** $\Sigma=\sum|x_j|\ge 3$ for the roots of $x^3-3\gamma x-1=0$ (AM–GM).

These lemmas open the reduction to $(\star)$; details follow in Parts III–VII.

---

# Part I — Domain reduction

### 0. Global theorem

Let $p$ be monic of degree 3 and $E(p)=\{z:\lvert p(z)\rvert=1\}$. Set
$L_0=\ell(E(z^3-1))$. Then

$$
\ell\bigl(E(p)\bigr)\le L_0,
$$

with equality (up to rotation and translation) for $p(z)=z^3-1$.

---

### 1. Step A — reduction (literature)

**Proposition (Eremenko–Hayman [EH99, Lemmas 5–6]; restated as Tao, Prop. 1.2,
[arXiv:2512.12455](https://arxiv.org/abs/2512.12455)).**
Let $n\ge1$. Then there exists a monic polynomial $p$ of degree $n$ which maximizes
$\ell(\partial E_1(p))$ among all such polynomials. Furthermore, for any such maximizer:

1. the lemniscate $\partial E_1(p)$ is **connected**;
2. $\partial E_1(p)$ **contains all critical points** of $p$;
3. after a translation (killing the $z^{n-1}$ coefficient) and a rotation
   ($p(z)\mapsto e^{-in\theta}p(e^{i\theta}z)$), one may assume the **normalization**
   $p(z)=z^n+a_{n-2}z^{n-2}+\cdots+a_0$ with $a_0\le0$ real
   (Tao, Remark 1.1 / Prop. 1.2).

**Checklist vs. this document.** These are exactly the properties used below:

| Property used in Parts I–VII | Covered by the citation? |
|------------------------------|--------------------------|
| Existence of a length maximizer | Yes (Prop. 1.2) |
| Connected lemniscate | Yes |
| All critical points on the lemniscate | Yes |
| Translation + rotation normalization, $a_0\le0$ | Yes |
| Non-connected / interior-critical cases need not be treated | Yes: they are **not** maximizers under Prop. 1.2 |

**Applicability to $n=3$ (no hidden restriction).** Tao’s Prop. 1.2 is stated for
**all** $n\ge1$; the EH99 lemmas it cites likewise hold for every fixed degree.
Nothing in the statement excludes $n=3$. In particular:

- the parenthetical “$n\ge2$ henceforth” early in Tao’s §1 applies to the *rest*
  of his asymptotic arguments, **not** to Prop. 1.2;
- Tao’s Theorem 1.1 (EHP for sufficiently large $n$) is **independent** of Prop. 1.2
  and is **not** used here;
- Prop. 1.2 does **not** assert uniqueness of the maximizer when $n\ge3$
  (Tao notes this explicitly and gives a non-maximizing normalized cubic in his
  Figure 3); uniqueness / the inequality $\ell\le L_0$ on the resulting family is
  the analytic work of Parts II–VII.

Thus the reduction Step A $\Rightarrow$ “normalized critical-on-$E$ cubic
$p(z)=z^3+Az+b$, $b\le0$” is exactly Prop. 1.2 specialized at $n=3$, with no
extra hypothesis.

**For $n=3$:** a normalized maximizer therefore has the form

$$
p(z)=z^3+Az+b,\qquad b\le 0,\quad\text{critical points on }E(p)=\{|p|=1\}.
$$

(The further restriction $b\in[-1,0]$ used in Step B follows from the critical
values lying on the unit circle, i.e. from critical-on-$E$, not from an extra
clause of Prop. 1.2.)

*Level of proof here:* **citation only** (not re-proved). The analytic work of this
document is conditional on accepting Prop. 1.2 as stated. The proofs of the
underlying [EH99] lemmas rely on quasiconformal mapping / Riemann–Hurwitz
(Tao’s footnote to Prop. 1.2); we do not claim an elementary reconstruction.
Tao also notes that, for *his* later large-$n$ estimates, critical-on-$E$ can be
replaced by Gauss–Lucas; **this document uses critical-on-$E$ as stated in
Prop. 1.2**, which is the stronger and still valid property of a maximizer.

---

### 2. Step B — parametrization d=3

Let $p(z)=z^3+Az+b$ with $b\in[-1,0]$ real and critical points on $E$.

The critical points satisfy $\zeta^2=-A/3$. Setting $u$ such that
$p(\zeta_{\pm})=b\pm u$ and $\lvert b\pm u\rvert=1$, we obtain

$$
u=\pm i\sqrt{1-b^2}
$$

(and $A=-3\zeta^2$, $\zeta^3=-u/2$).

Smooth parameter $\tau=(b+1)^{1/6}\in[0,1]$:

$$
b(\tau)=-1+\tau^6.
$$

**Real branch A.** Closed formula

$$
A(\tau)=\alpha\tau^2\bigl(1-\tfrac12\tau^6\bigr)^{1/3},
\qquad\alpha=3\cdot 2^{-1/3}
$$

**Complex branches A.** For each sign of $u$ and each cubic root
$\zeta$ of $-u/2$, $A=-3\zeta^2$ 

**Lemma B (coverage).** Every normalized critical-on-$E$ polynomial of degree 3
coincides with a point of this union of branches (up to $\tau\in[0,1]$).

---

### 3. Step C — inequality on the family (retained target)

The **retained** work of Parts III–VII is to prove, on the real critical-on-$E$ family
and, via Theorem F (Part III), on the complex branches:

$$
L(\tau)=\ell\bigl(E(z^3+A(\tau)z+b(\tau))\bigr)<L_0
\quad(\tau\in(0,1]).
$$

Labels such as “C-loc, C-18, C-glob, dense floating exclusion” refer to
**a posteriori numerical checks**. They are **not** part of the logical chain and are
**not** used below.

---

### 4. Assembly (conditional)

1. **A** (cited) ⇒ every maximizer is a normalized critical-on-$E$ polynomial.
2. **B** ⇒ these normalized polynomials lie in the parametrized family.
3. **C** (Parts III–VII) ⇒ on that family, $\ell<L_0$ except at $p_0$.

Hence, **assuming A**, every monic $p$ of degree 3 satisfies $\ell(E(p))\le L_0$.
If A is not granted, the document still claims only the family inequality **C**.

---

---

---

# Part II — Closed form of $L_0$

## Role of Part II

This part records the closed form of $L_0=\ell(E(z^3-1))$ and the monotonicity of the
associated hypergeometric term. The **retained** inequality on the critical-on-$E$
family is proved in Parts III–VII.

---

### 0. What is established in Part II

- **Theorem 3.** For $|b|\le1$,
  $$
  \ell\bigl(\{|z^3+b|=1\}\bigr)=2\pi\,{}_2F_1\!\left(\tfrac13,\tfrac13;1;b^2\right),
  $$
  and in particular
  $$
  L_0=\frac{2\pi\,\Gamma(1/3)}{\Gamma(2/3)^2}=\frac{3\,\Gamma(1/3)^3}{2\pi}.
  $$

- **P3.** The map $\kappa\mapsto 2\pi\,{}_2F_1(\tfrac13,\tfrac13;1;1-4\kappa^2)$ decreases
  from $L_0$ to $2\pi$ on $[0,\tfrac12]$.

---

### 1. Value of ${}_2F_1(\tfrac13,\tfrac13;1;1)$

Gauss's formula gives
$${}_2F_1(a,b;c;1)=\frac{\Gamma(c)\Gamma(c-a-b)}{\Gamma(c-a)\Gamma(c-b)}$$
for $\operatorname{Re}(c-a-b)>0$. With $a=b=\tfrac13$, $c=1$:
$$
{}_2F_1(\tfrac13,\tfrac13;1;1)=\frac{\Gamma(1)\,\Gamma(1/3)}{\Gamma(2/3)\,\Gamma(2/3)}
=\frac{\Gamma(1/3)}{\Gamma(2/3)^2}=1.4609984862\ldots
$$
hence
$$2\pi\,{}_2F_1(\tfrac13,\tfrac13;1;1)=9.17972422234315725\ldots=L_0 .$$

The hypergeometric term equals $L_0$ at $\kappa=0$ and $2\pi$ at $\kappa=\tfrac12$: it
**decreases** (see §3).

---

### 2. Length formulae

#### 2.1 Framework of the proof

The proof of $L_0$ below uses neither exterior uniformization nor Lagrange inversion:
once the hypergeometric form is known, a direct argument via Lemmas 1–2 suffices.
(The identity $\ell(E)=2\pi\sum h_n^2$ remains true elsewhere, but it is off the critical path.)

#### 2.2 Notations

$$p(z)=z^3+Az+b,\qquad A=3q^2,\quad q=\kappa^{1/3},\quad b=-\sqrt{1-4\kappa^2},\quad \kappa\in(0,\tfrac12].$$
Critical points $\pm iq$, critical values
$$v_\pm=p(\pm iq)=b\pm 2i\kappa,\qquad |v_\pm|^2=b^2+4\kappa^2=1,$$
hence **both critical values lie on the unit circle**: this is the normalized
"critical-on-$E$" branch. We denote $E=E(p)=\{|p|=1\}$ and $L(\kappa)=\ell(E)$.

#### 2.3 Lemma 1 (length formula)

> **Lemma 1.** Let $p$ be a polynomial of degree $d$ such that $E=\{|p|=1\}$ contains only
> finitely many critical points. Then

$$\ell(E)=\int_0^{2\pi}\ \sum_{p(z)=e^{i\psi}}\frac{1}{|p'(z)|}\ d\psi ,$$

> the sum being over the $d$ roots counted with multiplicity (the terms for critical roots
> being $+\infty$ on a set of $\psi$ of measure zero).

*Proof.* Away from critical points, $p$ is a local diffeomorphism; on $E$
minus the critical points, $|dp|=|p'||dz|$ and $|dp|=d\psi$ along $\{|\lambda|=1\}$.
The coarea formula (or simply the change of variable $\psi=\arg p(z)$ on each
regular arc of $E$, then summation over the sheets) gives the identity. The critical
points on $E$ are finite in number ($\le d-1$) and their images are finite, hence
of measure zero in $\psi$. $\square$

#### 2.4 Lemma 2 (Parseval–Gauss)

> **Lemma 2.** For $0\le r\le 1$ and $0<s<\tfrac12$:
$$\frac{1}{2\pi}\int_0^{2\pi}\bigl|1-re^{i\psi}\bigr|^{-2s}\,d\psi={}_2F_1(s,s;1;r^2).$$

*Proof.* For $r<1$, $\;(1-rx)^{-s}=\sum_{n\ge0}\frac{(s)_n}{n!}r^nx^n$ converges
normally on $|x|\le1$. Setting $x=e^{i\psi}$, the function
$f(\psi)=(1-re^{i\psi})^{-s}$ is in $L^2(0,2\pi)$ with Fourier coefficients
$\widehat f(n)=\frac{(s)_n}{n!}r^n$ ($n\ge0$). Since $|1-re^{i\psi}|^{-2s}=|f(\psi)|^2$,
Parseval gives
$$\frac1{2\pi}\int_0^{2\pi}|1-re^{i\psi}|^{-2s}d\psi=\sum_{n\ge0}\frac{(s)_n^2}{(n!)^2}r^{2n}
={}_2F_1(s,s;1;r^2).$$
For $r=1$: both sides are increasing in $r$, and $|1-e^{i\psi}|^{-2s}=(2\sin\frac\psi2)^{-2s}$
is integrable because $2s<1$; the monotone convergence theorem (on the left) and Abel's theorem
for series with positive terms (on the right) yield equality by passing to the limit
$r\uparrow1$. $\square$

With $s=\frac13$ and Gauss's formula ($c-a-b=\frac13>0$):
$$
{}_2F_1(\tfrac13,\tfrac13;1;1)=\frac{\Gamma(1/3)}{\Gamma(2/3)^2}. \tag{2.1}
$$

#### 2.5 Theorem 3 (the hypergeometric term is a lemniscate length)

> **Theorem 3.** For $|b|\le1$, the lemniscate $T_b:=\{z:|z^3+b|=1\}$ has length

$$\ell(T_b)=2\pi\,{}_2F_1\!\left(\tfrac13,\tfrac13;1;b^2\right).$$

> In particular

$$L_0=\ell(T_{-1})=\ell\bigl(E(z^3-1)\bigr)=2\pi\frac{\Gamma(1/3)}{\Gamma(2/3)^2}
=\frac{3\,\Gamma(1/3)^3}{2\pi}=9.179724222343157249\ldots$$
and $\ell(T_0)=2\pi$ (the unit circle).

*Proof.* Apply Lemma 1 to $p_b(z)=z^3+b$. The solutions of $p_b(z)=e^{i\psi}$
are the three cube roots of $e^{i\psi}-b$, and $|p_b'(z)|=3|z|^2=3|e^{i\psi}-b|^{2/3}$
for each. The sum over the fiber is therefore $3\cdot\frac{1}{3}|e^{i\psi}-b|^{-2/3}$, whence
$$\ell(T_b)=\int_0^{2\pi}\bigl|e^{i\psi}-b\bigr|^{-2/3}d\psi
=\int_0^{2\pi}\bigl|1-b\,e^{-i\psi}\bigr|^{-2/3}d\psi ,$$
and Lemma 2 with $r=|b|$, $s=\frac13$ concludes. For $b=-1$ we use (2.1); the second
expression follows from the reflection formula $\Gamma(1/3)\Gamma(2/3)=\frac{2\pi}{\sqrt3}$, which gives
$\Gamma(2/3)^{-2}=\frac{3\Gamma(1/3)^2}{4\pi^2}$, hence
$2\pi\Gamma(1/3)/\Gamma(2/3)^2=\frac{3\Gamma(1/3)^3}{2\pi}$. $\square$

*Remark.* $z^3+b$ has $0$ as its only critical point and $b$ as its only critical value;
for $|b|=1$ the critical value lies on the unit circle (case $p_0=z^3-1$), for $|b|<1$ it
lies inside. The formula is uniform in $b$.

### 3. P3 — monotonicity of the hypergeometric term

> **Proposition.** $\displaystyle H(\kappa):=2\pi\,{}_2F_1(\tfrac13,\tfrac13;1;1-4\kappa^2)$
> is strictly **decreasing** on $[0,\tfrac12]$, from $H(0)=L_0=9.1797\ldots$ to
$H(\tfrac12)=2\pi=6.2832\ldots$ In particular $H(\kappa)<L_0$ for $\kappa>0$.

*Proof.* ${}_2F_1(\frac13,\frac13;1;x)=\sum_{n\ge0}\frac{((1/3)_n)^2}{(n!)^2}x^n$ has
all its coefficients $>0$, hence is strictly increasing on $[0,1]$; and
$x(\kappa)=1-4\kappa^2$ is strictly decreasing on $[0,\frac12]$. The endpoint values come
from (2.1) and ${}_2F_1(\cdot;0)=1$. $\square$

Structural reading (Th. 3): $H(\kappa)=\ell(T_b)$ with $|b|=\sqrt{1-4\kappa^2}$
decreasing from $1$ to $0$; we deform the lemniscate of $z^3-1$ (length $L_0$) toward the
unit circle (length $2\pi$) by pulling the critical value inward. The decrease is therefore
geometrically natural. The **retained** comparison of Parts III–VII is the splitting
$L=G+D$.

---

---

# Part III — Decomposition $L=G+D$, Cardan upper bounds, collapse of branches

## EHP $d=3$ — decomposition $L=G+D$ with positive integrand, optimal upper bound of the defect, and collapse of branches

---

### 1. Exact normalization of the family

$p(z)=z^3+Az+b$, critical points $\pm\sqrt{-A/3}$, critical values $v_\pm=b\pm u$ with $u^2=-\frac{4A^3}{27}$. The condition « criticals on $E$ » is $|v_+|=|v_-|=1$.

> **Lemma 1.1 (exact).** Write $v_\pm=e^{i(\chi/2\pm\omega)}$ and set
>
> $$\kappa:=\tfrac12|\sin\omega|\in[0,\tfrac12],\qquad \beta_0:=|\cos\omega|=\sqrt{1-4\kappa^2}.$$
>
> Then $\frac{|A|^3}{27}=\kappa^2$, and up to rotation ($z\mapsto e^{i\vartheta}z$, $(A,b)\mapsto(Ae^{-2i\vartheta},be^{-3i\vartheta})$) we can take $\chi=0$, hence
>
> $$b=-\beta_0,\qquad A^3=27\kappa^2,\qquad A=3\kappa^{2/3}\omega_3,\ \ \omega_3^3=1 .$$

*Proof.* $|v_+-v_-|=2|\sin\omega|$ and $|v_+-v_-|=2|u|=\frac{4|A|^{3/2}}{3\sqrt3}$, whence $|A|^3=\frac{27}{4}\sin^2\omega=27\kappa^2$. $\square$

In particular the **full** family (all branches) is, up to rotation, the 1-parameter $\kappa\in(0,\frac12]$ equipped with the choice of a cube root. The real branch is $\omega_3=1$:
$$\boxed{\;p(z)=z^3+3\Bigl(\tfrac{1-b^2}{4}\Bigr)^{1/3}z+b,\qquad b=-\beta_0\;}$$
(closed form in $b$, equivalent to $b=-1+\tau^6$, $A=\alpha\tau^2(1-\tfrac{\tau^6}2)^{1/3}$, but without nested radical). The two ends: $\kappa=0$ is $p_0=z^3-1$; $\kappa=\frac12$ is $b=0$, $p=z^3+3\cdot2^{-2/3}z$.

> **Theorem F (collapse of branches, exact).** For $\omega^3=1$,
>
> $$p_{A\omega}(z)=z^3+A\omega z+b=p_A(\omega z),$$
>
> hence $E(p_{A\omega})=\omega^{-1}E(p_A)$ and $\ell(E(p_{A\omega}))=\ell(E(p_A))$.

*Consequence.* The « branches $A\notin\mathbb R$ » are not new cases: they are the order-3 rotations of the real branch. The count $336=112\ \text{real}+224\ \text{complex}=3\times112$ is exactly $3\times$ the real branch. *Check: `lemniscates_d3_kappa_Qsup.py` gives a deviation $\le6\cdot10^{-13}$ between the three lengths for $\kappa\in\{0.1,0.3,0.45\}$.* The whole « complex branches » part of the assisted chain is therefore superfluous.

*(Ancillary symmetry, exact: $-p(-z)=z^3+Az-b$ gives $L(A,b)=L(A,-b)$. The natural parameter at the boundary $\kappa=\frac12$ is thus $\sigma=b^2=1-4\kappa^2$, at which $L$ is regular; $\kappa$ there is a degenerate coordinate of order $\frac12$.)*

---

### 2. The cubic of the derivatives, and the exact variable

Let $\lambda=e^{i\phi}$, $m=\lambda-b$, $z_k$ the roots of $p(z)=\lambda$, and $u_k=p'(z_k)$. We denote $\Pi=(\lambda-v_+)(\lambda-v_-)=m^2+4\kappa^2$.

> **Lemma A (exact).** $e_1(u)=-3A$, $e_2(u)=0$, $e_3(u)=27\Pi$; in other words
>
> $$u^3+3Au^2-27\Pi=0 .$$
>
> On $|\lambda|=1$: $\Pi=2(\cos\phi+\beta_0)\,\lambda$, hence $|\Pi|=2|\cos\phi+\beta_0|$.

*Proof.* Vieta: $\sum z_k=0$, $e_2(z)=A$, $e_3(z)=m$. Newton gives $p_2=-2A$, $p_4=2A^2$, whence $\sum u_k=3p_2+3A=-3A$ and $\sum u_k^2=9p_4+6Ap_2+3A^2=9A^2$, thus $e_2(u)=\frac{(-3A)^2-9A^2}{2}=0$ — this is the symmetric form of $\sum_k 1/p'(z_k)=0$. Finally $\prod u_k=-\operatorname{disc}=27(m^2+\frac{4A^3}{27})=27\Pi$.  
For the second assertion, $v_+v_-=b^2+4\kappa^2=1$ and $v_++v_-=2b$ give $\Pi=\lambda^2-2b\lambda+1=\lambda(\lambda+\lambda^{-1}-2b)=2(\cos\phi-b)\lambda$. $\square$

> **Lemma B (exact).** Set $\zeta:=\dfrac{\kappa^2}{\Pi}=\dfrac{A^3}{27\Pi}$ and $\gamma$ a cube root of $\zeta$. Then $x_k:=\dfrac{(27\Pi)^{1/3}}{u_k}$ are the roots of
>
> $$x^3-3\gamma x-1=0,$$
>
> and, with $\Sigma(\zeta):=\sum_k|x_k|$,
>
> $$S(\phi):=\sum_k\frac1{|p'(z_k)|}=\frac{\Sigma(\zeta)}{3\,|\Pi|^{1/3}} .$$

$\Sigma$ depends only on $\zeta$ (and not on the choice of $\gamma$), because for $\omega^3=1$ the set of roots associated with $\gamma\omega$ is $\omega^{-1}\cdot$(set of $\gamma$).

*Proof.* $u=(27\Pi)^{1/3}y$ transforms Lemma A into $y^3+3\gamma y^2=1$ with $\gamma=\frac{A}{3\Pi^{1/3}}$, $\gamma^3=\frac{A^3}{27\Pi}=\zeta$; then $x=1/y$ gives $x^3-3\gamma x-1=0$, and $\sum|u_k|^{-1}=|27\Pi|^{-1/3}\sum|x_k|$. For the invariance: if $x$ is a root for $\gamma$, $\omega x$ is a root for $\gamma\omega^{-1}$, hence equality of the multisets of moduli. $\square$

*Check: relative error $\le2.6\cdot10^{-15}$ against the direct computation by solving $p(z)=\lambda$ (`lemniscates_d3_kappa_master_check.py`).*

### 3. Decomposition $L=G+D$: a positive integrand

> **Lemma C (AM–GM, exact).** $\prod_k x_k=1$, hence $\Sigma(\zeta)\ge3$, with equality if and only if $|x_1|=|x_2|=|x_3|=1$ (in particular $\zeta=0$).

> **Theorem B (decomposition, exact).** Set
>
> $$G(\beta_0):=\int_0^{2\pi}|\Pi|^{-1/3}\,d\phi
=2^{2/3}\!\!\int_0^\pi\!\!\frac{d\phi}{|\cos\phi+\beta_0|^{1/3}},\qquad
D:=\int_0^{2\pi}\frac{\Sigma(\zeta)-3}{3|\Pi|^{1/3}}\,d\phi .$$
>
> Then $L=G+D$ with $D\ge0$, and
> $$\boxed{\ L(\kappa)<L_0\iff D(\kappa)<\Delta_G(\kappa):=L_0-G(\beta_0)\ }$$
> ($\Leftrightarrow$, not $\Leftarrow$: the reformulation loses nothing).

This is the Gegenbauer bound of the previous rounds, but obtained **pointwise in $\phi$** and not via an integral inequality: the positivity is *under* the integral.  
**This is the decisive point:** $D$ is the integral of a pointwise $\ge0$ quantity, so the triangle inequality loses **nothing** — exactly the opposite of a cancellation-based comparison (where any triangle bound explodes). The splitting $L=G+D$ therefore supports a direct majorization of the defect.

**Quantitative diagnostic (numerical, not used in the proof).**
$$\frac{D}{\Delta_G}\in[0.49756,\ 0.50141]\quad\text{for } \kappa\in[10^{-4},\tfrac12],$$
decreasing in $\kappa$; limit at $0^+$: $0.5014055$. **The margin is a factor $2$, uniformly over the whole window** — and not $20\%$ as estimated in the previous round (that estimate compared $L$ to $L_0$ after bounding the *whole* $\Sigma$, thus after a subtraction of two large numbers; here the subtraction is done pointwise).

Previous round: we have $(L_0-L)/\kappa^{1/3}\to1.6251956$ (stable over $\kappa\in[10^{-5},10^{-3}]$ to within $10^{-8}$), compared to $2^{-2/3}B(\frac12,\frac23)=1.6297769$. The equality was a $0.28\%$ coincidence. *(Cross-check: $1.6251956\cdot2^{-1/6}=1.4473$, to compare with $c_1=1.4479$ measured independently in the variable $\tau$.)*

---

### 4. Closed form of $\Sigma$ ( $\Sigma$ is convex)

$\Sigma$ is not a function of a real variable (§2.1). Here is the exact object that replaces it.

> **Theorem C (Cardan–Chebyshev, exact).** Let
>
> $$P^3=\frac{1+\sqrt{1-4\zeta}}2,\qquad Q^3=\frac{1-\sqrt{1-4\zeta}}2$$
>
> (principal branch, $\operatorname{Re}\sqrt{\cdot}\ge0$, hence $|P|\ge|Q|$), $PQ=\gamma$,
>
> $$a:=|P|^2+|Q|^2,\qquad \rho:=2|PQ|=2|\gamma|=2|\zeta|^{1/3},\qquad \psi:=\arg(P\bar Q).$$
>
> Then $x_j=\omega^jP+\omega^{-j}Q$ ($\omega=e^{2i\pi/3}$) and
>
> $$\boxed{\ \Sigma(\zeta)=\sum_{j=0}^{2}\sqrt{a+\rho\,m_j}\ },\qquad
m_j:=\cos\Bigl(\psi+\frac{2\pi j}{3}\Bigr),$$
>
> where the triple $(m_j)$ satisfies exactly
> $$\sum_j m_j=0,\qquad \sum_j m_j^2=\tfrac32,\qquad \sum_j m_j^3=\tfrac34\cos3\psi,
\qquad \rho\le a .$$
*Proof.* $(\alpha+\beta)^3=\alpha^3+\beta^3+3\alpha\beta(\alpha+\beta)$ with
$\alpha=\omega^jP$, $\beta=\omega^{-j}Q$: $\alpha^3+\beta^3=P^3+Q^3=1$ and
$\alpha\beta=PQ=\gamma$, hence $x_j^3=1+3\gamma x_j$. Then
$|x_j|^2=|P|^2+|Q|^2+2\operatorname{Re}(\omega^{2j}P\bar Q)=a+\rho\cos(\psi+\frac{4\pi j}3)$
and $\{\frac{4\pi j}{3}\}=\{\frac{2\pi j}{3}\}$ mod $2\pi$. The three moments: $\sum\cos=0$;
$\sum\cos^2=\frac32+\frac12\sum\cos(2\psi+\frac{4\pi j}3)=\frac32$;
$\sum\cos^3=\frac34\sum\cos+\frac14\sum\cos(3\psi+2\pi j)=\frac34\cos3\psi$. Finally
$a\ge2|P||Q|=\rho$. $\square$

*Check: $6.2\cdot10^{-15}$ against direct resolution of the cubic.*

This is the correct substitute for “convexity of $\Sigma$”: a sum of **three** square roots
of an *affine* function of a trigonometric triplet with known moments. The concavity of
$\sqrt{\cdot}$ then works in the **right** direction, and gives the optimal upper bound on the defect.

---

### 5. Theorem D: upper bound on the defect, optimal leading constant

> **Lemma E (elementary, exact).** For all $s\ge-1$,

$$\sqrt{1+s}\ \le\ 1+\frac s2-\frac{s^2}8+\frac{s^3}{16} .$$

*Proof.* Let $g(s):=1+\frac s2-\frac{s^2}8+\frac{s^3}{16}-\sqrt{1+s}$. Then
$g'''(s)=\frac38\bigl(1-(1+s)^{-5/2}\bigr)$ has the sign of $s$, hence $g''$ attains its minimum
at $0$, where $g''(0)=-\frac14+\frac14=0$: thus $g''\ge0$ everywhere. With $g'(0)=0$, the convexity
of $g$ gives $g'\le0$ on $s<0$ and $g'\ge0$ on $s>0$, hence $g$ attains its minimum at $0$,
where $g(0)=0$. $\square$

> **Theorem D (exact).** With $g:=|\gamma|=|\zeta|^{1/3}$,

$$\Sigma(\zeta)\ \le\ 3\sqrt a-\frac{3g^2}{4a^{3/2}}+\frac{3g^3\cos3\psi}{8a^{5/2}} .$$

> Moreover, with

$$p_3(g):=\frac{1+\sqrt{1+4g^3}}2,\qquad
\bar a(g):=p_3^{2/3}+\frac{g^2}{p_3^{2/3}},\qquad
\underline a(g):=\max\bigl(2^{-2/3},\,2g\bigr),$$
we have $\underline a\le a\le\bar a$ and thus the **explicit radial upper bound**
$$\boxed{\ \Sigma(\zeta)\ \le\ \mathcal S^\sharp(g):=3\sqrt{\bar a}-\frac{3g^2}{4\bar a^{3/2}}
+\frac{3g^3}{8\underline a^{5/2}}\ }$$
with the **exact leading constant expansion**
$$\mathcal S^\sharp(g)=3+\tfrac34g^2+O(g^3),\qquad\text{and}\qquad
\Sigma=3+\tfrac34g^2+O(g^3)\ \text{(exact)} .$$

*Proof.* Theorem C then Lemma E with $s_j=\rho m_j/a\ge-1$:
$$\Sigma=\sqrt a\sum_j\sqrt{1+s_j}
\le\sqrt a\Bigl[3+\frac{\rho}{2a}\!\sum m_j-\frac{\rho^2}{8a^2}\!\sum m_j^2
+\frac{\rho^3}{16a^3}\!\sum m_j^3\Bigr]
=3\sqrt a-\frac{3\rho^2}{16a^{3/2}}+\frac{3\rho^3\cos3\psi}{64a^{5/2}},$$
and $\rho=2g$. Bounds on $a$: $|1-4\zeta|\le1+4g^3$ gives
$|P|^3\le\frac{1+\sqrt{1+4g^3}}2=p_3$, and $\operatorname{Re}\sqrt{1-4\zeta}\ge0$ gives
$|1+\sqrt{1-4\zeta}|\ge1$, i.e. $|P|^3\ge\frac12$, i.e. $|P|^2\ge2^{-2/3}$; since
$|P|^2|Q|^2=g^2$ and $\xi\mapsto\xi+g^2/\xi$ increases for $\xi\ge g$, we obtain
$a\le p_3^{2/3}+g^2p_3^{-2/3}=\bar a$, and $a\ge\max(2^{-2/3},2g)$ (AM–GM for the second).
The first two terms of the upper bound increase with $a$, the third decreases: hence
$\mathcal S^\sharp$. The expansion: $\bar a=1+g^2+\frac23g^3+O(g^6)$, therefore
$3\sqrt{\bar a}=3+\frac32g^2+O(g^3)$ and the second term removes $\frac34g^2$. For the
exact value of $\Sigma$, $P=1-\frac{\zeta}3+O(\zeta^2)$, $Q=\gamma(1+O(\zeta))$ give
$a=1+g^2-\frac23\operatorname{Re}\zeta+O(g^4)$ and $\rho=2g$, whence
$\Sigma=3+\frac32g^2-\frac34g^2+O(g^3)$. $\square$

**Why this is the decisive advance.** The upper bound of the previous round was
$\gamma\le\Omega^{-1/3}+\frac23\Omega^{-1}$, i.e., in the variable $g=\Omega^{-1/3}$,
$$\Sigma\le3+2g^2 .$$
The constant $2$ is replaced by $\frac34$, which is **the exact value**: a gain by a factor
$8/3$ on the defect. This is exactly what blocked P1 at $\kappa_0=4\cdot10^{-3}$
(the residue $0.29$ localized in $[\frac13,2\sqrt2]$ of §3 of the previous round is this factor).

*Quality, against exact $\sup_{|\zeta|=g^3}\Sigma$ (numerical):*

| $g$ | $0.05$ | $0.2$ | $0.5$ | $1$ | $2$ | $5$ |
|---|---|---|---|---|---|---|
| $\mathcal S^\sharp/\Sigma_{\max}$ | $1.00007$ | $1.0044$ | $1.0335$ | $1.0848$ | $1.1314$ | $1.1575$ |

---

### 6. Theorem E: $G$, $\Delta_G$, and the budget

> **Theorem E (exact).** With $k=\frac{1+\beta_0}2$, $\varepsilon:=1-k=\frac{1-\beta_0}2$ and
$\Phi(e):=e^{1/6}\,{}_2F_1(\tfrac12,\tfrac12;\tfrac76;e)$,

$$G(\beta_0)=2^{1/3}\!\int_0^1\frac{|x-k|^{-1/3}}{\sqrt{x(1-x)}}\,dx
=2^{1/3}B\bigl(\tfrac23,\tfrac12\bigr)\bigl[\Phi(\varepsilon)+\Phi(1-\varepsilon)\bigr].$$
In particular $G$ is symmetric in $\varepsilon\mapsto1-\varepsilon$ (this is the parity
$b\mapsto-b$),
$$G(1)=2^{1/3}B\bigl(\tfrac23,\tfrac12\bigr)\,{}_2F_1(\tfrac12,\tfrac12;\tfrac76;1)=
2^{1/3}B\bigl(\tfrac16,\tfrac12\bigr)=L_0,$$
$$G(0)=2\,\Bigl[2^{1/3}B\bigl(\tfrac23,\tfrac12\bigr)\Phi(\tfrac12)\Bigr]
=2\pi\frac{\Gamma(2/3)}{\Gamma(5/6)^2}=6.6774760\ldots,$$
and $\Delta_G=L_0-G=2^{1/3}B(\tfrac23,\tfrac12)\,\varepsilon^{1/6}\bigl(1+O(\varepsilon^{5/6})\bigr)$,
which recovers Th. I' of the previous round
($2^{1/3}B(\frac23,\frac12)=2^{1/6}B(\frac12,\frac23)\cdot2^{1/6}$, with
$\varepsilon=\frac{1-\beta_0}2$).

*Proof.* $|\Pi|=2|\cos\phi+\beta_0|$ and $\phi=2\theta$, $x=\sin^2\theta$ give the
first form with $k=\sin^2(\phi_c/2)=\frac{1+\beta_0}2$. For the second, split at $x=k$;
on $(k,1)$, $x=k+(1-k)s$ then Pfaff
${}_2F_1(\frac12,\frac23;\frac76;-\frac{1-k}k)=k^{1/2}{}_2F_1(\frac12,\frac12;\frac76;1-k)$
gives $\int_k^1=B(\frac23,\frac12)\Phi(1-k)$; the other half is the image under $x\mapsto1-x$.
The constant of the asymptotics comes from the connection formula at $z=1$
($c-a-b=\frac16$) and from $\Gamma(\frac16)\Gamma(\frac56)=\frac{\pi}{\sin(\pi/6)}=2\pi$, which
gives the coefficient $-1+2=1$. $\square$

*Check: the closed form agrees with quadrature to $10^{-9}$ on $16$ values of $\kappa$.*

$$\beta=0.9:\ \bigl|\{\theta:|\cos\theta+\beta|\le\tfrac12\}\bigr|=\pi-\arccos(-0.4)=1.1593,$$

$$\beta=1:\qquad\qquad\qquad\qquad\ \ =\pi-\tfrac{2\pi}3=1.0472 .$$

---

# Part IV — Chain of upper bounds and master inequality $(\star)$

## Retained chain for the splitting $L=G+D$
*Continuation of Part III (Theorems C, D, E and Lemma E). We (i) write elementary integrals, (ii) treat monotonicity of $\mathcal N(\Omega)\Omega^{-1/3}$, (iii) prove a lower bound for $\Delta_G$, (iv) close $D<\Delta_G$ over $\kappa\in(0,\frac12]$ via $(\star)$ and Parts V–VII.*

### 1. Exact reduction: the variable $\varepsilon$

We keep the notation of Part III: real family
$p(z)=z^3+Az+b$, $A=3\kappa^{2/3}$, $b=-\beta_0$, $\beta_0=\sqrt{1-4\kappa^2}$,
$\lambda=e^{i\phi}$, $\Pi=(\lambda-v_+)(\lambda-v_-)$, $\zeta=\kappa^2/\Pi$,
$g=|\zeta|^{1/3}$, $\Omega=|\Pi|/\kappa^2=g^{-3}$, and
$$L=\int_0^{2\pi}\!\frac{\Sigma(\zeta)}{3|\Pi|^{1/3}}\,d\phi=G+D,\qquad
G=\int_0^{2\pi}\!\frac{d\phi}{|\Pi|^{1/3}},\qquad
D=\int_0^{2\pi}\!\frac{\Sigma-3}{3|\Pi|^{1/3}}\,d\phi\ \ge0 .$$

> **Lemma 1 (normalisation).** Set $\varepsilon:=\frac{1-\beta_0}2$. Then

$$\boxed{\ \kappa^2=\varepsilon(1-\varepsilon)\ }$$

> and $\varepsilon\mapsto\kappa$ is an increasing bijection from $(0,\frac12]$ onto $(0,\frac12]$.

*Proof.* $\kappa^2=\frac{1-\beta_0^2}4=\frac{(1-\beta_0)(1+\beta_0)}4 =\varepsilon\cdot\frac{1+\beta_0}2=\varepsilon(1-\varepsilon)$. $\square$

This is the missing identity: it replaces the approximate inequalities
$\varepsilon\in[\kappa^2,2\kappa^2]$ used up to now, and makes **all** powers
of $\kappa$ exactly computable in $\varepsilon$.

> **Lemma 2 ($x$ chart).** With $x:=\cos^2\frac\phi2=\frac{1+\cos\phi}2\in(0,1)$:

$$|\Pi|=4\,|x-\varepsilon|,\qquad d\phi=\frac{dx}{\sqrt{x(1-x)}},\qquad
\Omega=\frac{4|x-\varepsilon|}{\varepsilon(1-\varepsilon)} .$$
In particular $\Omega$ runs over $\bigl(0,\frac4\varepsilon\bigr)$ and the base point
($\Omega=0$, i.e. $\lambda$ on the critical locus) is $x=\varepsilon$.

*Proof.* $|\Pi|=2|\cos\phi+\beta_0|=2|2x-1+\beta_0|=4\bigl|x-\frac{1-\beta_0}2\bigr|$.
Then $dx=-\sqrt{x(1-x)}\,d\phi$ and $\phi:0\to\pi$ corresponds to $x:1\to0$. $\square$

> **Proposition 3 (master inequality).** Let $\mathcal N:(0,\infty)\to[0,\infty)$ be such that
$\Sigma(\zeta)-3\le\mathcal N(|\zeta|^{-1})$ for every admissible $\zeta$. Set

$$\mathcal I(\varepsilon):=\int_0^1\frac{\mathcal N(\Omega)}{\Omega^{1/3}}\,
\frac{dx}{\sqrt{x(1-x)}},\qquad \Omega=\frac{4|x-\varepsilon|}{\varepsilon(1-\varepsilon)} .$$
Then $L<L_0$ as soon as
$$\boxed{\ \frac{\mathcal I(\varepsilon)}{\kappa}\ <\
\frac{3}{2}\cdot\frac{\Delta_G}{\kappa^{1/3}}
\ =\ \frac{3\cdot2^{1/3}}{2}\cdot\frac{M(\varepsilon)}{(1-\varepsilon)^{1/6}}\ }
\tag{$\star$}$$
where $M$ is defined in §3 by $\Delta_G=2^{1/3}\varepsilon^{1/6}M(\varepsilon)$.

*Proof.* By parity $\phi\mapsto-\phi$ and $|\Pi|=\kappa^2\Omega$,
$$D\le\int_0^{2\pi}\frac{\mathcal N(\Omega)}{3|\Pi|^{1/3}}d\phi
=\frac{2}{3\kappa^{2/3}}\int_0^\pi\frac{\mathcal N(\Omega)}{\Omega^{1/3}}d\phi
=\frac{2\,\mathcal I(\varepsilon)}{3\kappa^{2/3}},$$
and $L<L_0\iff D<\Delta_G$. We divide by $\kappa$ and use
$\kappa^{1/3}=(\varepsilon(1-\varepsilon))^{1/6}$. $\square$

Two additional charts are used in §5. With $x=\varepsilon\upsilon$ :
$$\frac{\mathcal I}{\kappa}=\frac{1}{\sqrt{1-\varepsilon}}
\int_0^{1/\varepsilon}\frac{\mathcal N(\Omega)}{\Omega^{1/3}}\,
\frac{d\upsilon}{\sqrt{\upsilon(1-\varepsilon\upsilon)}},\qquad
\Omega=\frac{4|\upsilon-1|}{1-\varepsilon}
\tag{$\upsilon$ chart}$$
and, for $\Omega_1\le\frac4{1-\varepsilon}$, parametrising the two branches
$\upsilon_\pm=1\pm\frac{(1-\varepsilon)\Omega}4$ (hence $d\upsilon=\pm\frac{1-\varepsilon}4d\Omega$) :
$$\int_{\{\Omega\le\Omega_1\}}\!\!\frac{\mathcal N}{\Omega^{1/3}}
\frac{d\upsilon}{\sqrt{\upsilon(1-\varepsilon\upsilon)}}
=\frac{1-\varepsilon}{4}\int_0^{\Omega_1}\frac{\mathcal N(\Omega)}{\Omega^{1/3}}\,
w_\varepsilon(\Omega)\,d\Omega,\quad
w_\varepsilon(\Omega):=\sum_{\pm}\frac{1}{\sqrt{\upsilon_\pm(1-\varepsilon\upsilon_\pm)}} .
\tag{$\Omega$ chart}$$
The $\Omega$ chart is the technical point of the trick: it **decouples** the majorant (integrated in
$\Omega$, without weight) from the geometric weight (bounded by an envelope), and makes any
monotonicity hypothesis on $\mathcal N(\Omega)\Omega^{-1/3}$ unnecessary.

---

### 2. The elementary integrals: a single closed formula

**Theorem $\Upsilon$ (exact).** For every $\mu<1$,

$$
\int_0^\pi\frac{d\phi}{\Omega^{\mu}}
=\Bigl(\frac{\kappa^2}4\Bigr)^{\mu}\Upsilon_\mu(\varepsilon),
\qquad
\Upsilon_\mu(\varepsilon)
:=\int_0^1\frac{\lvert x-\varepsilon\rvert^{-\mu}}{\sqrt{x(1-x)}}\,dx.
$$

$$
\Upsilon_\mu(\varepsilon)
=B\bigl(1-\mu,\tfrac12\bigr)
\Bigl[
\varepsilon^{\frac12-\mu}\,F_\mu(\varepsilon)
+(1-\varepsilon)^{\frac12-\mu}\,F_\mu(1-\varepsilon)
\Bigr],
\qquad
F_\mu={}_2F_1\bigl(\tfrac12,\tfrac12;\tfrac32-\mu;\cdot\bigr).
$$

The integral diverges for $\mu\ge1$.

*Proof.* On $(\varepsilon,1)$ set $x=\varepsilon+(1-\varepsilon)s$; we obtain
$(1-\varepsilon)^{\frac12-\mu}B(1-\mu,\frac12)\,{}_2F_1(\frac12,1-\mu;\frac32-\mu;-\frac{1-\varepsilon}{\varepsilon})$,
which via Pfaff's transformation (with $a=\frac12$) becomes
$\varepsilon^{1/2}\,{}_2F_1(\frac12,\frac12;\frac32-\mu;1-\varepsilon)$;
the other half is the image under $x\mapsto1-x$.
This is the calculation of Theorem E with generic $\mu$ instead of $\mu=\frac13$. $\square$

**Three useful integrals.** With $\kappa^2=\varepsilon(1-\varepsilon)$:

- **$\mu=\frac13$** (Th. E):
  $$
  \int_0^{2\pi}\frac{d\phi}{\lvert\Pi\rvert^{1/3}}
  =2^{1/3}\Upsilon_{1/3}
  =2^{1/3}B\bigl(\tfrac23,\tfrac12\bigr)
  \bigl[\Phi(\varepsilon)+\Phi(1-\varepsilon)\bigr]
  =G.
  $$

- **$\mu=\frac56$** (majorant $\Omega^{-1/2}$):
  $$
  \frac1\kappa\int_0^\pi\Omega^{-5/6}\,d\phi
  =\frac{B(\frac16,\frac12)}{2^{5/3}}
  \bigl[
  (1-\varepsilon)^{1/3}F_{5/6}(\varepsilon)
  +\varepsilon^{1/3}F_{5/6}(1-\varepsilon)
  \bigr]
  \longrightarrow 4{,}9449
  \quad\text{at }0^+.
  $$

- **$\mu=1$** (divergence at the base point):
  $$
  \kappa^2\int_0^{2\pi}\frac{d\phi}{\lvert\Pi\rvert}=+\infty.
  $$

**Necessity of splitting.** A global bound in powers of $\Omega$ does not close
$(\star)$ uniformly: near $\Omega\to0$ we have $\Sigma-3\sim2\sqrt3\,\Omega^{-1/6}$,
which forces a too singular term (logarithmic via $\Upsilon_{1/2}$). We therefore treat
separately $\Omega\lesssim4$ (weight $\Omega^{-1/6}$) and $\Omega\gtrsim4$ (weight $\Omega^{-2/3}$).

---

### 3. Lower bound for $\Delta_G$

**Theorem $\Delta$ (exact representation).**

$$
\Delta_G=2^{1/3}\,\varepsilon^{1/6}\,M(\varepsilon),
\qquad
M(\varepsilon):=\int_0^{1/\varepsilon}\!\!N(\upsilon)\,\frac{d\upsilon}{\sqrt{1-\varepsilon\upsilon}},
\qquad
N(\upsilon):=\frac{\upsilon^{-1/3}-\lvert\upsilon-1\rvert^{-1/3}}{\sqrt\upsilon}.
$$

and $M(0^+)=B\bigl(\tfrac12,\tfrac23\bigr)=2{,}5871096\ldots$

**Factor dictionary (to avoid mixing normalizations).** With the retained identities
$\kappa^2=\varepsilon(1-\varepsilon)$ and $\Delta_G=2^{1/3}\varepsilon^{1/6}M(\varepsilon)$:

- $B\bigl(\tfrac12,\tfrac23\bigr)=B\bigl(\tfrac23,\tfrac12\bigr)\approx2{,}58711$;
- as $\varepsilon\to0^+$, $M(\varepsilon)\to B\bigl(\tfrac12,\tfrac23\bigr)$, hence
  $$
  \Delta_G\sim 2^{1/3}B\bigl(\tfrac12,\tfrac23\bigr)\,\varepsilon^{1/6}
  \approx 3{,}25955\,\varepsilon^{1/6};
  $$
- since $\kappa^2=\varepsilon(1-\varepsilon)\sim\varepsilon$, one has $\kappa^{1/3}\sim\varepsilon^{1/6}$, and therefore
  $$
  \frac{\Delta_G}{\kappa^{1/3}}\ \longrightarrow\ 2^{1/3}B\bigl(\tfrac12,\tfrac23\bigr)
  \approx 3{,}25955
  \qquad(\varepsilon\to0^+).
  $$
  In particular the asymptotic coefficient is **$3{,}25955$**, not a smaller endpoint
  constant of the form $2{,}808\ldots$ (the latter appeared only in an abandoned
  numerical monotonicity approach and is **not** used here).
- On $(0,\tfrac12]$ one always has $\varepsilon(1-\varepsilon)\le\varepsilon$, hence
  $\kappa^{1/3}=(\varepsilon(1-\varepsilon))^{1/6}\le\varepsilon^{1/6}$. The proved lower bound of
  Theorem $\Delta'$ is written in the $\varepsilon$-chart; conversion to a $\kappa^{1/3}$-budget
  for $(\star)$ uses $\kappa^{1/3}=(\varepsilon(1-\varepsilon))^{1/6}$ exactly.

*Proof.* By Lemma 2 applied to $\varepsilon$ and to $\varepsilon=0$,
$$\Delta_G=L_0-G=2^{1/3}\int_0^1\bigl[y^{-1/3}-|y-\varepsilon|^{-1/3}\bigr]\frac{dy}{\sqrt{y(1-y)}}$$
(we swapped $y=1-x$; for $\varepsilon=0$, $\int_0^1y^{-1/3}\frac{dy}{\sqrt{y(1-y)}} =B(\frac12,\frac16)$ indeed gives $L_0=2^{1/3}B(\frac16,\frac12)$). The change
$y=\varepsilon\upsilon$ extracts $\varepsilon^{-1/3}\cdot\varepsilon^{1/2}=\varepsilon^{1/6}$ and leaves
exactly $M(\varepsilon)$.

For $M(0^+)=\int_0^\infty N$, we split at $\upsilon=1$:
$$\int_0^1\!\bigl[\upsilon^{-5/6}-\upsilon^{-1/2}(1-\upsilon)^{-1/3}\bigr]d\upsilon
=6-B\bigl(\tfrac12,\tfrac23\bigr),$$
and, by $\upsilon\mapsto1/w$, $\int_1^\infty N=\int_0^1w^{-7/6}\bigl[1-(1-w)^{-1/3}\bigr]dw =-\frac{1}{1/6}-B\bigl(-\tfrac16,\tfrac23\bigr)$, using the identity
$\int_0^1w^{a-1}[(1-w)^{b-1}-1]dw=B(a,b)-\frac1a$ (both sides are analytic in $a$ on
$\operatorname{Re}a>-1$ and coincide for $a>0$). Finally
$$\frac{B(-\frac16,\frac23)}{B(\frac12,\frac23)}
=\frac{\Gamma(-\frac16)\Gamma(\frac76)}{\Gamma(\frac12)^2}
=\frac{-\Gamma(\frac56)\Gamma(\frac16)}{\pi}=\frac{-2\pi}{\pi}=-2,$$
hence $M(0^+)=6-B-6+2B=B(\frac12,\frac23)$. $\square$

> **Theorem $\Delta'$ (lower bound).** For every $\varepsilon\in(0,\frac12]$,

$$M(\varepsilon)\ \ge\ B\bigl(\tfrac12,\tfrac23\bigr)+T(\varepsilon)-E(\varepsilon),\qquad
T(\varepsilon):=\int_{1/\varepsilon}^\infty\!|N|,\quad
E(\varepsilon):=\int_{1/2}^{1/\varepsilon}\!|N|\Bigl[\tfrac1{\sqrt{1-\varepsilon\upsilon}}-1\Bigr],$$
with $T(\varepsilon)\ge\frac25\varepsilon^{5/6}$. If furthermore
$E(\varepsilon)\le\frac{181}{100}\varepsilon^{5/6}$ on $(0,\frac15]$
(Prop. V1; the weaker $\frac75$ would also suffice for the boxed form), then
$$\boxed{\ M(\varepsilon)\ \ge\ B\bigl(\tfrac12,\tfrac23\bigr)-\varepsilon^{5/6}
\qquad\text{and}\qquad
\Delta_G\ \ge\ 2^{1/3}\bigl[B(\tfrac12,\tfrac23)\,\varepsilon^{1/6}-\varepsilon\bigr].\ }$$
(On $[\frac15,\frac12]$ the closure uses the chord form of Part VI rather than this
$\varepsilon^{5/6}$-budget alone.)
*Proof.* $N>0$ on $(0,\frac12)$ and $N<0$ on $(\frac12,\infty)$ (since
$\upsilon^{-1/3}>|\upsilon-1|^{-1/3}\iff\upsilon<|\upsilon-1|\iff\upsilon<\frac12$). Write
$\frac1{\sqrt{1-\varepsilon\upsilon}}=1+r$, $r\ge0$:
$$M=\int_0^{1/\varepsilon}\!N+\int_0^{1/2}\!Nr+\int_{1/2}^{1/\varepsilon}\!Nr
\ \ge\ \Bigl[B(\tfrac12,\tfrac23)+T\Bigr]+0-E,$$
since $\int_0^{1/\varepsilon}N=\int_0^\infty N+\int_{1/\varepsilon}^\infty|N|$ and
$\int_0^{1/2}Nr\ge0$. For $T$: the mean value theorem gives, for
$\upsilon\ge2$,
$$|N(\upsilon)|=\frac{(\upsilon-1)^{-1/3}-\upsilon^{-1/3}}{\sqrt\upsilon}
=\frac1{\sqrt\upsilon}\int_{\upsilon-1}^{\upsilon}\frac{dt}{3t^{4/3}}
\ \ge\ \frac{\upsilon^{-4/3}}{3\sqrt\upsilon}=\frac{\upsilon^{-11/6}}3,$$
hence $T\ge\frac13\int_{1/\varepsilon}^\infty\upsilon^{-11/6}d\upsilon=\frac25\varepsilon^{5/6}$
(legitimate since $\frac1\varepsilon\ge2$). Finally
$\frac75-\frac25=1$, and $\varepsilon^{1/6}\varepsilon^{5/6}=\varepsilon$. $\square$

At $\varepsilon=\frac12$, Theorem $\Delta'$ gives
$\Delta_G\ge2^{1/3}\bigl[2.5871\cdot0.8909-0.5\bigr]=2.2739$ (exact value $2.5022$), and as
$\varepsilon\to0$ the optimal asymptotics $2^{1/3}B(\frac12,\frac23)\varepsilon^{1/6}$. This
lower bound is used in $(\star)$.

---

### 4. Upper bounds of $\Sigma$

Recall (Theorem C): $x^3-3\gamma x-1=0$, $\gamma^3=\zeta$, $P^3=\frac{1+\sqrt{1-4\zeta}}2$,
$Q^3=\frac{1-\sqrt{1-4\zeta}}2$, $x_j=P\omega^j+Q\bar\omega^{\,j}$,
$|x_j|^2=a+\rho m_j$ with $a=|P|^2+|Q|^2$, $\rho=2|PQ|=2g$,
$m_j=\cos(\psi+\frac{2\pi j}3)$, $\psi=\arg(P\bar Q)$.

#### 4.1 An exact identity, then Cauchy–Schwarz

> **Theorem M.** Let $X:=\max_j|x_j|$. Then

$$\sum_j|x_j|^2=3a,\qquad
\boxed{\ \Sigma=X+\sqrt{3a-X^2+\tfrac2X}\ }\qquad(\text{exact identity}),$$
and consequently
$$X\ge\sqrt a\qquad\text{and}\qquad
\boxed{\ \Sigma\ \le\ \sqrt{6a+\frac4X}\ \le\ \sqrt{6a+\frac{4}{\sqrt a}}\ }$$
(the last step valid as soon as $a\ge3^{-2/3}$, which is always the case).
$$

*Proof.* $\sum m_j=0$ gives $\sum|x_j|^2=3a$. If $x_3$ attains the maximum, then
$|x_1x_2|=\frac{|x_1x_2x_3|}{|x_3|}=\frac1X$ since $\prod x_j=1$, hence
$$(|x_1|+|x_2|)^2=|x_1|^2+|x_2|^2+2|x_1x_2|=(3a-X^2)+\frac2X,$$
which is the identity. Then $X^2\ge\frac13\sum|x_j|^2=a$ (max $\ge$ quadratic mean), and
$(u+v)^2\le2(u^2+v^2)$ with $u=X$, $v=|x_1|+|x_2|$ gives
$\Sigma^2\le2\bigl(X^2+3a-X^2+\frac2X\bigr)=6a+\frac4X$. Finally $\theta\mapsto6\theta+4\theta^{-1/2}$
is increasing for $\theta\ge3^{-2/3}$, and $X\ge\sqrt a$. $\square$

**Why this is the right upper bound.** Cauchy–Schwarz is asymptotically *exact* here: when
$g\to\infty$, $X\sim\sqrt{3g}$ and $|x_1|+|x_2|\sim\sqrt{3g}$, the two terms become equal. With
$a\sim2g$ we obtain $\sqrt{12g+\frac{4}{\sqrt{2g}}}=2\sqrt{3g}+\frac{0.4082}{g}+O(g^{-5/2})$,
to be compared with the exact value $2\sqrt{3g}+\frac1{3g}$ and the upper bound $3\sqrt a=3\sqrt{2g} =1.2247\cdot2\sqrt{3g}$ from Theorem D.

#### 4.2 Bounding $a$

> **Lemma $A^\sharp$.** Set $\sigma:=g^3$ and

$$\xi_+:=\Bigl(\frac{1+\sqrt{1+4\sigma}}2\Bigr)^{2/3},\qquad
\xi_-:=\max\Bigl\{\Bigl(\frac{1+\sqrt{(1-4\sigma)^+}}2\Bigr)^{2/3},
\Bigl(\frac{\max(1,\sqrt{|4\sigma-1|})}2\Bigr)^{2/3}\Bigr\}.$$
Then $|P|^2\in[\xi_-,\xi_+]$, $a=|P|^2+\frac{g^2}{|P|^2}$ exactly, and therefore
$$\underline a(g):=\xi_-+\frac{g^2}{\xi_+}\ \le\ a\ \le\
A^\sharp(g):=\max\Bigl\{\xi_++\frac{g^2}{\xi_+},\ \xi_-+\frac{g^2}{\xi_-}\Bigr\}.$$

*Proof.* $|P|^2|Q|^2=|PQ|^2=g^2$ gives the identity $a=\xi+g^2/\xi$ with $\xi=|P|^2$;
this function is convex in $\xi$, hence bounded above by the max at the two ends of the admissible
interval, and bounded below by $\xi_-+g^2/\xi_+$. Bounds on $\xi$: with
$w:=\sqrt{1-4\zeta}$ ($\operatorname{Re}w\ge0$), $|P|^3=\frac{|1+w|}2$ and
$|w|^2=|1-4\zeta|\in\bigl[|4\sigma-1|,1+4\sigma\bigr]$. On one hand
$|1+w|\le1+|w|\le1+\sqrt{1+4\sigma}$. On the other hand $|1+w|\ge\max(1,|w|)$ since
$\operatorname{Re}w\ge0$; and, as $\operatorname{Re}\sqrt z=\sqrt{\frac{|z|+\operatorname{Re}z}2}$,
$$\operatorname{Re}w=\sqrt{\frac{|1-4\zeta|+1-4\operatorname{Re}\zeta}2}\ \ge\ \sqrt{1-4\sigma}
\quad(4\sigma\le1),$$
hence $|1+w|\ge1+\sqrt{1-4\sigma}$. $\square$

*(Check: $A^\sharp(g)=\max_{|\zeta|=g^3}a(\zeta)$ to $10^{-14}$ on $g\in[0.01,1.2]$ — the
upper bound is in fact an equality.)*

#### 4.3 Region $\Omega\le3$: the upper bound $\mathcal N_A$

> **Corollary M$_A$.** For $g\ge3^{-1/3}$ (i.e., $\Omega\le3$),

$$\boxed{\ \Sigma\ \le\ 2\sqrt{3g}+\frac1{2g}\ }
\qquad\text{i.e.}\qquad
\Sigma-3\ \le\ \mathcal N_A(\Omega):=2\sqrt3\,\Omega^{-1/6}+\tfrac12\Omega^{1/3}-3 .$$

*Proof (logical dependence).* By Theorem M and Lemma $A^\sharp$, the claimed
$\mathcal N_A$ follows once $6A^\sharp+4(A^\sharp)^{-1/2}\le\bigl(2\sqrt{3g}+\frac1{2g}\bigr)^2$
for $g\ge3^{-1/3}$. The **definitive** verification is Proposition V2
(Part VII §2.4): $A^\sharp=m^2+n^2$ with the rational parametrization, and
$\mathcal C(w)\ge q(\sqrt w)>0$ on $w\le\frac14$, which covers the whole zone
$\Omega\le3$ since $3^{-1/3}>2^{-4/3}$. (Do not use asymptotic $\eta$-bounds for
$A^\sharp$; the argument is the rational parametrization + Prop. V2.) $\square$

#### 4.4 Region $\Omega\ge3$: the upper bound $\mathcal N_B$

> **Corollary M$_B$.** For $0<g\le3^{-1/3}$ (i.e., $\Omega\ge3$),

$$\boxed{\ \Sigma\ \le\ 3+\tfrac34g^2+\tfrac74g^3\ }
\qquad\text{i.e.}\qquad
\Sigma-3\ \le\ \mathcal N_B(\Omega):=\tfrac34\Omega^{-2/3}+\tfrac74\Omega^{-1} .$$

*Proof.* Theorem D (already proved) with $\cos3\psi\le1$:
$$\Sigma\le3\sqrt{\bar a}-\frac{3g^2}{4\bar a^{3/2}}+\frac{3g^3}{8\underline a^{5/2}},$$
where we take $\bar a\le1+u$, $u:=g^2+\frac23g^3$ (since $\xi_+\le(1+g^3)^{2/3}\le1+\frac23g^3$ and
$g^2/\xi_+\le g^2$, the branch $\xi_-$ being dominated for $g\le3^{-1/3}$), and
$\underline a$ from Lemma $A^\sharp$. Lemma E gives
$3\sqrt{1+u}\le3\bigl(1+\frac u2-\frac{u^2}8+\frac{u^3}{16}\bigr)$. The function
$$g\longmapsto 3\Bigl(1+\tfrac u2-\tfrac{u^2}8+\tfrac{u^3}{16}\Bigr)-3
-\frac{3g^2}{4(1+u)^{3/2}}+\frac{3g^3}{8\underline a(g)^{5/2}}-\tfrac34g^2-\tfrac74g^3$$
is $\le0$ on $(0,3^{-1/3}]$: it is an explicit one-variable algebraic inequality
(**V3** of §6). Its behavior at $0^+$ is $\bigl(1+\frac38-\frac74\bigr)g^3<0$ and its
relative supremum is $\sup(\cdot+\frac34g^2)/g^3=1.6339<\frac74$, attained near
$g=0.63$ (where $\underline a$ has an angular point, $4g^3=1$). $\square$

**Remark (leading constant).** The coefficient $\frac34$ is exact
($\Sigma=3+\frac34g^2-\frac58g^3\cos(\arg\zeta)+O(g^4)$, cf. Th. D); we note in passing the exact
identity
$$\cos3\psi=\frac{1-|1-4\zeta|}{4|\zeta|},$$
which gives $\cos3\psi\le\frac1{2g^3}-1$ for $g^3\ge\frac14$ and explains why the cubic
term is *negative* at large $g$; we do not need it here, $\frac74$ being sufficient.

#### 4.5 On the monotonicity of $\mathcal N\Omega^{-1/3}$

It is **not necessary**:

* on the region $\Omega\le3$ we integrate **in $\Omega$** ($\Omega$ chart), hence no substitution
 of $\Omega$ by a lower bound is made;
* on the region $\Omega\ge3$, the upper bound $\mathcal N_B(\Omega)\Omega^{-1/3} =\frac34\Omega^{-1}+\frac74\Omega^{-4/3}$ is decreasing **by construction** (sum of
 negative powers), which allows $\Omega\ge4|\upsilon-1|$.

This is what makes it possible to avoid the open question "Is $\Sigma$ monotone in $|\Pi|$?"

---

### 5. Passage to Parts VI–VII

The uniform bound $\mathcal I/\kappa\le3{,}797$ and the closure of $(\star)$ are proved in
Parts VI–VII (Theorems Z, W, $\Lambda$, U and V1–V3). The zone decomposition
$\{\Omega\le3\}$ / $\{\Omega\ge3\}$ with majorants $\mathcal N_A$, $\mathcal N_B$ is the
one used there.

---

# Part V — V1 and preparation of bounds V2–V3

## EHP $d=3$ — analytic closure of V1, V2, V3

*Continuation of Part IV. We establish $|\Pi|=4|x-\varepsilon|$ and state V1–V3.
**Definitive** proofs of V2/V3 (sign of $q'$, integer positivity, domain partition
$g\ge2^{-4/3}$ / $g\le3^{-1/3}$, rational majorants) are in **Part VII**. Decimals in
this Part V are either approximations of exact thresholds or a-posteriori checks.*

---

### 0. The identity $|\Pi|=4|x-\varepsilon|$ is correct (Lemma 0)

The critic's objection is based on $b=-\kappa^2$. **This is false in this normalization**: the family is $p(z)=z^3+Az+b$ with
$$A=3\kappa^{2/3},\qquad b=-\beta_0,\qquad \beta_0=\sqrt{1-4\kappa^2},$$
that is, the **constant coefficient is $-\beta_0$**, not $-\kappa^2$ ; $\kappa$ appears in $b$ only via $\beta_0$. The constraint that fixes this normalization is 'critical values on $E$': $v_\pm=b\pm2i\kappa$ and $|v_\pm|=1$, i.e.
$$b^2+4\kappa^2=1 .$$

> **Lemma 0.** With $\Pi(\lambda)=(\lambda-v_+)(\lambda-v_-)$, $\lambda=e^{i\phi}$,
$x=\cos^2\frac\phi2$ and $\varepsilon=\frac{1-\beta_0}2$ :

$$|\Pi|=2|\cos\phi+\beta_0|=4\,|x-\varepsilon|,
\qquad\text{and simultaneously}\qquad \kappa^2=\varepsilon(1-\varepsilon).$$

*Proof.* $v_+v_-=b^2+4\kappa^2=1$ and $v_++v_-=2b$, so
$(1-\bar\lambda v_+)(1-\bar\lambda v_-)=1-2b\bar\lambda+\bar\lambda^{2}$. On $|\lambda|=1$,
$|\lambda-v|=|1-\bar\lambda v|$, so
$$|\Pi|=|1-2b\bar\lambda+\bar\lambda^2|=|\bar\lambda|\,|\lambda+\bar\lambda-2b|
=2|\cos\phi-b|=2|\cos\phi+\beta_0| .$$
Then $\cos\phi=2x-1$ gives $|\Pi|=2|2x-1+\beta_0|=4|x-\frac{1-\beta_0}2|$. Finally
$\kappa^2=\frac{1-\beta_0^2}4=\frac{(1-\beta_0)}2\cdot\frac{(1+\beta_0)}2=\varepsilon(1-\varepsilon)$.
$\square$

There is therefore **no** contradiction: the two identities $|\Pi|=4|x-\varepsilon|$ and
$\kappa^2=\varepsilon(1-\varepsilon)$ coexist because $\varepsilon$ is defined from
$\beta_0$, and $b=-\beta_0$. The 'constraint' $\kappa^2=\beta_0$ invoked by the critic comes from the erroneous hypothesis $b=-\kappa^2$.

*Exact check (`check_V123.py`, $\kappa=3/10$): $|v_+v_-|=1$,
$\kappa^2-\varepsilon(1-\varepsilon)=0$ symbolically, and $|\Pi|=4|x-\varepsilon|$ to $10^{-12}$
at five values of $\phi$.*

---

### 1. V1: $E(\varepsilon)$ bounded, and $\Delta_G$ lower bounded on $(0,\frac12]$

Recall (Th. $\Delta$, $\Delta'$): $\Delta_G=2^{1/3}\varepsilon^{1/6}M(\varepsilon)$,
$$M(\varepsilon)=\int_0^{1/\varepsilon}\!N(\upsilon)\frac{d\upsilon}{\sqrt{1-\varepsilon\upsilon}},\qquad
N(\upsilon)=\frac{\upsilon^{-1/3}-|\upsilon-1|^{-1/3}}{\sqrt\upsilon},$$
$$M\ \ge\ B(\tfrac12,\tfrac23)+T-E,\quad T\ge\tfrac25\varepsilon^{5/6},\quad
E(\varepsilon)=\int_{1/2}^{1/\varepsilon}\!|N|\Bigl[\tfrac1{\sqrt{1-\varepsilon\upsilon}}-1\Bigr]d\upsilon .$$

#### 1.1 The key lemma: an exact power inequality

> **Lemma $\psi$.** For all $\upsilon>1$,

$$\psi(\upsilon):=\upsilon\,|N(\upsilon)|=\sqrt\upsilon\Bigl[(\upsilon-1)^{-1/3}-\upsilon^{-1/3}\Bigr]
\ \le\ \tfrac13(\upsilon-1)^{-5/6},$$
with asymptotic equality to second order as $\upsilon\to\infty$.

*Proof.* Set $t=1-\frac1\upsilon\in(0,1)$, hence $\upsilon=\frac1{1-t}$ and
$\upsilon-1=\upsilon t$. Then
$$\psi=\upsilon^{1/6}\bigl(t^{-1/3}-1\bigr),\qquad
\tfrac13(\upsilon-1)^{-5/6}=\tfrac13\upsilon^{-5/6}t^{-5/6},$$
and the inequality is equivalent to $\upsilon\,(t^{-1/3}-1)\le\frac13t^{-5/6}$, i.e. (multiplying
by $3t^{5/6}(1-t)>0$) to
$$3\bigl(t^{1/2}-t^{5/6}\bigr)\le 1-t .$$
With $t=m^6$, $m\in(0,1)$, this becomes $m^6-3m^5+3m^3-1\le0$, and
$$m^6-3m^5+3m^3-1=(m-1)^2(m+1)\bigl(m^3-2m^2-m-1\bigr).$$
On $(0,1)$: $(m-1)^2\ge0$, $m+1>0$ and $m^3-2m^2-m-1\le m^2(m-2)-m-1<0$. $\square$

The **double** root at $m=1$ explains the subtlety: $\psi=\frac13\upsilon^{-5/6}(1+\frac2{3\upsilon}+\dots)$
vs $\frac13(\upsilon-1)^{-5/6}=\frac13\upsilon^{-5/6}(1+\frac5{6\upsilon}+\dots)$.

#### 1.2 Reduction of $E$ to a Beta integral

Write $\bigl(1-s\bigr)^{-1/2}-1=\dfrac{s}{\sqrt{1-s}\,(1+\sqrt{1-s})}=s\,k(s)$, exact identity,
with $k(s)=\frac1{y+y^2}$, $y=\sqrt{1-s}$.

> **Proposition V1.** For all $\varepsilon\in(0,\frac12]$, with
> $m_0:=\int_0^1(1-s^2)^{-5/6}ds=\frac12B(\frac12,\frac16)$ and
> $\kappa_N:=\int_{1/2}^1|N|$ (Part VII §4.4: $\kappa_N<0{,}4469$):

$$\boxed{\;E(\varepsilon)\ \le\
\frac{2\,\varepsilon^{5/6}}{3\,(1-\varepsilon)^{1/3}}\cdot
\frac{m_0+\sqrt{1-\varepsilon}\,(m_0-3)}{1+\sqrt{1-\varepsilon}}
\;+\;\Bigl[(1-\varepsilon)^{-1/2}-1\Bigr]\kappa_N\;}$$

In particular, with the **rational** majorants of Part VII §4
($m_0<3{,}64306$, $\kappa_N<0{,}4469$), one gets on $\varepsilon\in(0,\frac15]$ the certified form
$$
E(\varepsilon)\ \le\ \frac95\varepsilon^{5/6}+\frac1{100}\varepsilon^{5/6}
=\frac{181}{100}\,\varepsilon^{5/6}.
$$
(The shorthand “$1{,}81\,\varepsilon^{5/6}$” means exactly $\frac{181}{100}\varepsilon^{5/6}$.)

*Proof.* **(a) Part $\upsilon\in(\frac12,1)$.** There $\varepsilon\upsilon\le\varepsilon$, hence
$(1-\varepsilon\upsilon)^{-1/2}-1\le(1-\varepsilon)^{-1/2}-1$, whence the second term. For
$\kappa_N$: since $(1-t)^{-1/2}$ is convex on $[0,\frac12]$,
$(1-t)^{-1/2}\le1+2(\sqrt2-1)t$, so
$$\kappa_N=\int_0^{1/2}\!\frac{t^{-1/3}}{\sqrt{1-t}}dt-\int_{1/2}^1\!\upsilon^{-5/6}d\upsilon
\le\tfrac32 2^{-2/3}+2(\sqrt2-1)\tfrac35 2^{-5/3}-6(1-2^{-1/6}).$$
(Integer form of this chord bound: Part VII §4.4.)

**(b) Part $\upsilon>1$.** With $r_\varepsilon(\upsilon)=\varepsilon\upsilon\,k(\varepsilon\upsilon)$ and Lemma $\psi$:
$$\int_1^{1/\varepsilon}\!\!|N|r_\varepsilon\,d\upsilon
=\int_1^{1/\varepsilon}\!\!\psi(\upsilon)\,\varepsilon\,k(\varepsilon\upsilon)\,d\upsilon
\le\frac13\int_\varepsilon^1\Bigl(\frac\omega\varepsilon-1\Bigr)^{-5/6}\!k(\omega)\,d\omega
=\frac{\varepsilon^{5/6}}3\,I(\varepsilon),\quad
I(\varepsilon)=\int_\varepsilon^1\frac{k(\omega)\,d\omega}{(\omega-\varepsilon)^{5/6}},$$
where $\omega=\varepsilon\upsilon$.

**(c) Closed form of $I$.** The change $\omega=1-y^2$ ($d\omega=-2y\,dy$,
$k=\frac1{y(1+y)}$) then $y=\sqrt{c}\,s$, $c:=1-\varepsilon$, gives
$$I(\varepsilon)=2\int_0^{\sqrt c}\frac{(c-y^2)^{-5/6}}{1+y}\,dy
=\frac{2}{c^{1/3}}\,\Phi(c),\qquad
\Phi(c):=\int_0^1\frac{(1-s^2)^{-5/6}}{1+\sqrt c\,s}\,ds .$$

**(d) Upper bound for $\Phi$.** With $b=\sqrt c$,
$\frac1{1+bs}=\frac1{1+b}+\frac{b(1-s)}{(1+b)(1+bs)}$ and $1+bs\ge1$ give
$$\Phi(c)\le\frac1{1+b}\Bigl[m_0+b\int_0^1(1-s)(1-s^2)^{-5/6}ds\Bigr]
=\frac{m_0+b\,(m_0-3)}{1+b},$$
since $\int_0^1 s(1-s^2)^{-5/6}ds=3$. Combining (a)–(d) yields the boxed bound. $\square$

*A posteriori check (not part of the proof):* the bound is about $1{,}451\,\varepsilon^{5/6}$ as
$\varepsilon\to0$ (exact $E/\varepsilon^{5/6}\to1{,}3715$), and stays above the true $E/\varepsilon^{5/6}$ on $(0,\frac12]$.

### 2. V2: rational parametrization of $A^\sharp$, and correction of Corollary M$_A$

#### 2.1 An error in the published proof of M$_A$

The proof of M$_A$ uses "$\xi_+=g(1+\eta)$ with $\eta\le\frac1{3g^{3/2}}$". This is **false**,
and in the wrong direction: with $\sigma=g^3$,
$$\eta=\frac1{3\sqrt\sigma}+\frac1{18\,\sigma}+O(\sigma^{-3/2}),$$
and numerically $\eta(\sigma=\frac13)=0.6863>0.5774=\frac1{3\sqrt\sigma}$,
$\eta(\sigma=8)=0.12440>0.11785$. The segment "$g\ge0.755$" of M$_A$ was therefore not proved
either. The parametrization below repairs **all** of the corollary at once.

#### 2.2 The parametrization

> **Lemma P.** On $\{|\zeta|=\sigma\}$, $\xi_+=\max|P|^2$ satisfies: writing $y:=\xi_+^3$,
> $y$ is a root of $y^2-y(1+2\sigma)+\sigma^2=0$. Setting $\sqrt{1+4\sigma}=1+2p$ ($p\ge0$):

$$\boxed{\;\sigma=p(1+p),\qquad \xi_+=(1+p)^{2/3},\qquad
A^\sharp=\xi_++\frac{g^2}{\xi_+}=(1+p)^{2/3}+p^{2/3}\;}$$
i.e., with $m=p^{1/3}$, $n=(1+p)^{1/3}$:
$$n^3-m^3=1,\qquad g=mn,\qquad A^\sharp=m^2+n^2,\qquad
n-m=\frac1{m^2+mn+n^2}=\frac1{A^\sharp+g}.$$
Moreover $s:=A^\sharp+g$ satisfies the **rational** equation $s^3-3gs^2=1$, i.e.
$g=\frac{s^3-1}{3s^2}$, and $s\mapsto g$ is increasing.
$$

*Proof.* $|P|^3=\frac{|1+w|}2$, $w=\sqrt{1-4\zeta}$, $\operatorname{Re}w\ge0$; the maximum of
$|1+w|$ on $|\zeta|=\sigma$ is $1+\sqrt{1+4\sigma}$ (attained at $\zeta=-\sigma$), hence
$y=\xi_+^3=\bigl(\frac{1+\sqrt{1+4\sigma}}2\bigr)^2=\frac{1+2\sigma+\sqrt{1+4\sigma}}2$, which is
indeed a root of $y^2-y(1+2\sigma)+\sigma^2=0$. With $\sqrt{1+4\sigma}=1+2p$ we have
$\sigma=p+p^2$ and $y=(1+p)^2$. Then $g^2=\sigma^{2/3}=(p(1+p))^{2/3}$ and
$g^2/\xi_+=p^{2/3}$. Finally $(n-m)(n^2+nm+m^2)=n^3-m^3=1$, $(n-m)^2=A^\sharp-2g=s-3g$ and
$(n-m)^{-1}=s$ give $s^{-2}=s-3g$, i.e. $s^3-3gs^2=1$; and
$\frac{dg}{ds}=\frac{3s^4+6s}{9s^4}>0$. $\square$

*(Check: $A^\sharp$ recalculated by both formulas coincides to $10^{-25}$; $s^3-3gs^2-1=0$
to $10^{-25}$.)*

**Dominant branch.** $A^\sharp=\max\{\xi_++\frac{g^2}{\xi_+},\ \xi_-+\frac{g^2}{\xi_-}\}$ equals the
branch $\xi_+$ as soon as $\xi_+\xi_-\ge g^2$. For $\sigma\in[\frac14,\frac12]$ ($\xi_-=2^{-2/3}$)
this writes $\frac{1+p}2\ge p(1+p)$, i.e. $p\le\frac12$; for $\sigma\ge\frac12$
($\xi_-^3=\sigma-\frac14$) this writes $p^2+p\ge\frac14$, i.e. $p\ge\frac14$. Since
$g\ge3^{-1/3}\iff\sigma\ge\frac13\iff p\ge0.2638$, both regimes are covered: on
$g\ge3^{-1/3}$, $A^\sharp=m^2+n^2$.

#### 2.3 Reduction of V2 to a polynomial

By Theorem M it suffices that $6A^\sharp+4(A^\sharp)^{-1/2}\le\bigl(2\sqrt{3g}+\frac1{2g}\bigr)^2$,
i.e. $F\ge0$ with (using $6A^\sharp-12g=6(n-m)^2=6s^{-2}$ and $A^\sharp=s-g$)
$$F=\frac{2\sqrt3}{\sqrt g}+\frac1{4g^2}-\frac6{s^2}-\frac4{\sqrt{s-g}} .$$

> **Lemma W.** Set $w=s^{-3}$. Then, **identically**,

$$\frac{\sqrt g}{2\sqrt3}\,F
=1+\frac38\frac{\sqrt w}{(1-w)^{3/2}}-\sqrt{w(1-w)}-\frac2{\sqrt3}\sqrt{\frac{1-w}{2+w}}
\ =:\ \mathcal C(w).$$

*Proof.* $g=\frac{s^3-1}{3s^2}=\frac{s(1-w)}3$ and $s-g=\frac{2s^3+1}{3s^2}$, hence
$\frac{g}{s-g}=\frac{1-w}{2+w}$, $\frac{\sqrt g}{s^2}=\sqrt{\frac{w(1-w)}3}$ and
$g^{-3/2}=3\sqrt3\,\sqrt w\,(1-w)^{-3/2}$; we divide $F$ by $2\sqrt3/\sqrt g$. $\square$

> **Proposition V2 (preparatory statement).** $\mathcal C(w)\ge q(\sqrt w)$ where
>
> $$
> q(W)=\Bigl(1-\sqrt{\tfrac23}\Bigr)-\tfrac58W+\tfrac34\sqrt{\tfrac23}\,W^2
> -\tfrac38\sqrt{\tfrac23}\,W^4,
> $$
> $q$ is strictly decreasing on $[0,\frac12]$, and $q(\frac12)>0$. Hence $\mathcal C>0$ for
> all $w\le\frac14$, i.e. all $g\ge2^{-4/3}$ — in particular on the whole zone
> $\Omega\le3$ ($g\ge3^{-1/3}\subset\{g\ge2^{-4/3}\}$).

*Sketch (full algebraic proof: Part VII §2.4).* The estimates
$(1-w)^{-3/2}\ge1$, $\sqrt{w(1-w)}\le\sqrt w$, and the Taylor majorant of
$f(w)=\frac{1-w}{2+w}$ give $\mathcal C(w)\ge q(W)$. For the derivative,
$$
q'(W)=-\frac58+\frac32\sqrt{\tfrac23}\,W(1-W^2),
$$
and $\frac32\sqrt{\frac23}=\sqrt{\frac32}<\frac54$ with $W(1-W^2)\le\frac12$ yields
$q'(W)<0$ on $[0,\frac12]$ (no vanishing denominator). Positivity of $q(\frac12)$ is the
integer inequality $264^2>6\cdot107^2$ (Part VII §2.4 (iv)). $\square$

The exact threshold used in the closure is $g\ge2^{-4/3}$ (which covers
$\Omega\le3$). Decimal cutoffs such as $0{,}755$ or $0{,}397$ are **not** part of the
logical statement.

---

### 3. V3: the exact minimum of $a$, and a polynomial inequality of degree 6

#### 3.1 The exact minimum (instead of $\underline{a}$)

**Lemma $a_{\min}$.** On $|\zeta|=\sigma=g^3$, the minimum of $a$ equals:

- if $\sigma\le\frac14$ and $\sigma=q(1-q)$ with $q\in[0,\frac12]$:
  $$
  \min a=(1-q)^{2/3}+q^{2/3} ;
  $$
- if $\sigma\ge\frac14$:
  $$
  \min a=2g.
  $$

Moreover, for $\sigma\le\frac14$,
$$
a\ \ge\ \ell(g):=\rho+\frac{g^2}{\rho},
\qquad
\rho=(1-2g^3)^{2/3},
$$
and $\ell(g)\ge1$ for $g\le\frac34$.

*Proof.* We have
$$
|1+w|^2=1+|1-4\zeta|+2\operatorname{Re}w,
\qquad
\operatorname{Re}w
=\Biggl(\frac{|1-4\zeta|+1-4\operatorname{Re}\zeta}{2}\Biggr)^{1/2},
$$
with
$$
|1-4\zeta|=\sqrt{1-8\sigma\cos\theta+16\sigma^2}.
$$
Both terms decrease in $\cos\theta$, hence the minimum is at $\zeta=\sigma>0$.

If $\sigma\le\frac14$: $w=\sqrt{1-4\sigma}$,
$$
\xi_{\min}=\Biggl(\frac{1+\sqrt{1-4\sigma}}{2}\Biggr)^{2/3}.
$$
With $\sqrt{1-4\sigma}=1-2q$ we have $\sigma=q(1-q)$ and $\xi_{\min}=(1-q)^{2/3}$, then
$g^2/\xi_{\min}=q^{2/3}$. Since $\xi\mapsto\xi+g^2/\xi$ increases for $\xi\ge g$ and
$\xi_{\min}\ge2^{-2/3}\ge g$ (because $g\le(\frac14)^{1/3}=2^{-2/3}$), the minimum of $a$ is attained
at $\xi_{\min}$.

If $\sigma\ge\frac14$: $\zeta=\sigma$ gives $w=i\sqrt{4\sigma-1}$, $|1+w|=2\sqrt\sigma$,
$\xi=g$, $a=2g$, which is the absolute minimum by AM–GM.

Lower bound: $q\le2g^3$ (since $q(1-q)=g^3$, $q\le\frac12$) hence
$\rho=(1-2g^3)^{2/3}\le(1-q)^{2/3}$, and the minimum of $\xi+g^2/\xi$ on
$[\rho,(1-q)^{2/3}]$ is at $\rho$ (again $\rho\ge g$). Finally $\ell\ge1\iff\rho(1-\rho)\le g^2$,
and by finite increments
$$
\rho(1-\rho)
\le(1-x)^{2/3}\cdot\frac{2}{3}x(1-x)^{-1/3}
\le\frac{2}{3}x
=\frac{4}{3}g^3
\le g^2
$$
for $g\le\frac34$, with $x=2g^3$. $\square$

*(The quantity $\underline{a}=\xi_-+g^2/\xi_+$ from the previous document was $0{,}98$ at $g=0{,}63$,
vs $a_{\min}=1{,}26$: it is this loss that made V3 tight to $7\%$.)*

#### 3.2 An exact rational upper bound

**Lemma R.** For $0\le u\le4$:
$$
1-(1+u)^{-3/2}\le\dfrac{\frac32u}{1+\frac54u}
$$
(and the inequality is trivial for $u\ge4$).

*Proof.* The inequality is equivalent to $(1+u)^{3/2}\le\frac{1+\frac54u}{1-\frac14u}$, i.e. after
squaring, to $(1+u)^3(1-\frac u4)^2\le(1+\frac54u)^2$. Now
$$
\Bigl(1+\tfrac54u\Bigr)^2-(1+u)^3\Bigl(1-\tfrac u4\Bigr)^2
=\frac{u^3}{16}\bigl(5+5u-u^2\bigr)\ \ge\ 0
\quad\text{for }u\le\tfrac{5+\sqrt{45}}2=5{,}854.
$$
(Polynomial identity verified symbolically.) $\square$

Relative error $<2\%$ on $u\le0{,}71$ — this is what makes V3 comfortable.

#### 3.3 V3

Theorem D with $\cos3\psi\le1$, $\bar a\le1+u$, $u=g^2v$, $v=1+\frac23g$, and
$a\ge a_{\min}$ give $\Sigma-3\le\frac34g^2+\frac74g^3$ as soon as
$$
\Xi(g):=\frac3{4g}\Bigl[1-(1+u)^{-3/2}\Bigr]
-\frac38gv^2+\frac3{16}g^3v^3
+\frac38a_{\min}^{-5/2}
\ \le\ \frac34.
$$
**Proposition V3 (preparatory).** $\Xi(g)\le\frac34$ on $(0,3^{-1/3}]$. More precisely
$$
\Xi(g)\ \le\ \tfrac38\,Z(g)+\tfrac38\,a_{\min}^{-5/2},
$$
with
$$
Z(g)=2g+\tfrac23g^2-\tfrac{43}{36}g^3-\tfrac32g^4-g^5-\tfrac29g^6.
$$
**Definitive** bound (Part VII §3.3): $Z\le\frac{15}{16}$ and
$\Xi\le\frac{93}{128}<\frac34$, with the partition of domains
$\sigma\le\frac14$ / $\sigma\ge\frac14$, thresholds $g=2^{-2/3}$ and $g=3^{-1/3}$ kept **exact**
(no reliance on rounded cutoffs $0{,}755$ or $0{,}63$).

*Proof.* By Lemma R,
$$
\frac3{4g}\bigl[1-(1+u)^{-3/2}\bigr]\le\frac{9}{8}\frac{gv}{1+\frac54g^2v},
$$
hence, grouping the first three terms of $\Xi$ under the common denominator
$1+\frac54g^2v\ge1$:
$$
\Xi-\tfrac38a_{\min}^{-5/2}
\le\frac38\Bigl[
\frac{gv\bigl(2-\frac23g-\frac54g^2v^2\bigr)}{1+\frac54g^2v}
+\frac12g^3v^3\Bigr]
\le\frac38\Bigl[gv\bigl(2-\tfrac23g-\tfrac54g^2v^2\bigr)+\tfrac12g^3v^3\Bigr]
=\frac38Z(g),
$$
the last step using that the bracket is $\ge0$ on $(0,3^{-1/3}]$ (it equals $0{,}2529$ at
$g=3^{-1/3}$ and decreases). Expanding $gv(2-\frac23g)=2g+\frac23g^2-\frac49g^3$ and
$-\frac54g^3v^3+\frac12g^3v^3=-\frac34g^3(1+\frac23g)^3$ gives the form of $Z$.

*Bound on $Z$:* $Z\le Z_5:=2g+\frac23g^2-\frac{43}{36}g^3-\frac32g^4-g^5$. On $[0,\frac15]$,
$Z_5\le2g+\frac23g^2\le0{,}427$. On $[\frac15,3^{-1/3}]$, $Z_5''=\frac43-\frac{43}6g-18g^2-20g^3<0$
(already $-0{,}98$ at $g=\frac15$), hence $Z_5$ is concave and bounded above by its tangent at
$g_0=\frac{57}{100}$:
$$
Z_5(g)\le Z_5(g_0)+Z_5'(g_0)(g-g_0)
=0{,}916888-0{,}043183\,(g-0{,}57)
\le0{,}93287<\tfrac{14}{15}.
$$
Thus $\Xi\le\frac38\cdot0{,}93287+\frac38\cdot1=0{,}72483$ for $g\le2^{-2/3}$ (where $a_{\min}\ge\ell\ge1$),
and for $g\in[2^{-2/3},3^{-1/3}]$, $a_{\min}=2g\ge2^{1/3}$ gives
$\Xi\le\frac38 Z(2^{-2/3})+\frac38(2\cdot2^{-2/3})^{-5/2}=0{,}3287+0{,}2104=0{,}5391$. $\square$

*(Check: $\max Z=0{,}90986$ at $g=0{,}560$; $\max\Xi_{\text{exact}}=0{,}5213$ at $g=0{,}354$.)*

---

### 4. Status of the chain

| Element | Status |
|---|---|
| $\|\Pi\|=4\|x-\varepsilon\|$, $\kappa^2=\varepsilon(1-\varepsilon)$ | **proved** (Lemma 0) |
| Lemma $\psi$ ($\upsilon\|N\|\le\frac13(\upsilon-1)^{-5/6}$) | **proved** (exact factorization) |
| V1 : $E\le\frac{2\varepsilon^{5/6}}{3(1-\varepsilon)^{1/3}}\frac{m_0+\sqrt{1-\varepsilon}(m_0-3)}{1+\sqrt{1-\varepsilon}}+[(1-\varepsilon)^{-1/2}-1]\kappa_N$ | **proved** |
| $E\le\frac{181}{100}\varepsilon^{5/6}$ on $(0,\frac15]$ | **proved** (Prop. V1 + Part VII §4 rationals) |
| $\Delta_G\ge2^{1/3}[B(\frac12,\frac23)\varepsilon^{1/6}-\varepsilon]$ on $(0,\frac12]$ | **proved** (Th. $\Delta'$) |
| $(\star)$ on $(0,\frac15]$ / $[\frac15,\frac12]$ | **proved** in Part VI (Th. U + $\Delta'$ / chord) |
| $\mathcal I/\kappa\le3{,}797$ | **proved** (Part VI: Th. Z, W, $\Lambda$, U) |
| Lemma P, Prop. V2 ($g\ge2^{-4/3}$) | **definitive proof in Part VII §1–2** |
| Lemma $a_{\min}$, Lemma R, Prop. V3 | **definitive proof in Part VII §3** |
| Rational bounds for $B,\pi,m_0,\kappa_N,\ldots$ | **Part VII §4** |

> **Reading note.** Part V §2–3 is a **preparatory** account of V2/V3 (parametrization and
> reduction). The **complete** sign/monotonicity arguments with integer inequalities
> ($264^2>6\cdot107^2$, $Z\le\frac{15}{16}$, $\Xi\le\frac{93}{128}$) are in **Part VII**.
> Do not treat a Part V summary line as a substitute for Part VII.

**Closure of this branch.** The four quadratures $W_1,W_2,\Lambda_1, \Lambda_2$ **are written and proved** (Part VI §1–3:
$W_1=\ln\frac{\sqrt3+\sqrt7}2+\frac\pi3$, $W_2=\frac{\sqrt7-1}2$, $W_3$ by a positive-term series,
$\Lambda_1=\Lambda_{\log}=\ln\frac{16S_+^2S_-^2}9\le\ln\frac{256}9$, $\Lambda_2$
reduced to $\Lambda_1$), with $\mathcal I/\kappa\le3.797<3.86$. **V2** (§2.3), **V3** (§3.3) and the rational bounds of the
constants are proved in Part VII. Nothing further
**remains** in this analytic branch (except the domain reduction, cited).

**Available margin reserves** (if one wishes to raise the $4\%$ of $\varepsilon=\frac15$):
(i) three-piece weight envelope ($-4\%$ on $\mathrm A$); (ii) $\mathcal N_B$ replaced
by $\min(\mathcal N_B,\mathcal N_{\text{Th.M}})$; (iii) V2 valid already for $g\ge0.397$ allows
shifting the boundary $\Omega=3$; (iv) direct treatment of $E$ on $\upsilon\in(1,2)$ (gain
$\sim0.15$ on the constant of V1).

---

# Part VI — Quadratures and bound $\mathcal I/\kappa$

## Index of named statements used in the closure

| Name | Location | Statement (one line) |
|------|----------|----------------------|
| Th. $\Delta$, $\Delta'$ | Part IV §3 | Exact form / lower bound for $\Delta_G$ |
| Prop. V1 | Part V §1; rationals in VII §4 | $E(\varepsilon)\le\frac{181}{100}\varepsilon^{5/6}$ on $(0,\frac15]$ |
| Th. Z | Part VI §1 | Master reduction to $\mathcal I/\kappa$ and weight $w_\varepsilon$ |
| Th. W | Part VI §2 | Zone $\Omega\le3$: closed $W_j$ and uniform $U_A$ |
| Th. $\Lambda$ / Cor. $\Lambda_2$ | Part VI §3 | Zone $\Omega\ge3$: $\Lambda_{\log}$ and $U_B$ |
| Th. U | Part VI §3.1 | $\mathcal I/\kappa\le U_A+U_B<3{,}80$ |
| Prop. V2 | Part VII §2 | $\mathcal C(w)\ge q(\sqrt w)>0$ for $w\in[0,\frac14]$ |
| Prop. V3 | Part VII §3 | $\Xi(g)\le\frac{93}{128}<\frac34$ on $(0,3^{-1/3}]$ |

### Domain partition for the radial majorants (exact thresholds)

| Region | Exact condition | Tool |
|--------|-----------------|------|
| Zone A | $\Omega\le3\iff g\ge3^{-1/3}$ | $\mathcal N_A$, Th. W; covered by V2 since $3^{-1/3}>2^{-4/3}$ |
| Zone B | $\Omega\ge3\iff g\le3^{-1/3}$ | $\mathcal N_B$, Th. $\Lambda$; V3 on $(0,3^{-1/3}]$ |
| V2 domain | $g\ge2^{-4/3}\iff w\le\frac14$ | Prop. V2 (strictly contains Zone A) |
| V3 domain | $0<g\le3^{-1/3}$ | Prop. V3 |
| Split $\sigma=\frac14$ | $g=4^{-1/3}=2^{-2/3}$ | Lemma $a_{\min}$: $a_{\min}=(1-q)^{2/3}+q^{2/3}$ vs $2g$ |

Decimals such as $0{,}397$ or $0{,}755$ appearing in preparatory text are **approximations** of
$2^{-4/3}$ or former draft cutoffs; the **logical** thresholds are the exact powers above.

## EHP $d=3$ — quadratures $W_j,\Lambda_j$ and uniform bound $\mathcal I/\kappa\le 3{,}80$

*Analytical document. Every inequality is proved; decimal evaluations serve only
to compare two constants already bounded. No machine certificate intervenes in the
logical chain: scripts were used only for posterior verification.*

We **(1)** write and prove the closed forms of §5 of
Part IV and deduce the uniform bound; **(2)** audit Theorems
C, D, E and Lemma E of Part III.

---

### 0. Summary of achievements of this round

| # | Statement | Status |
|---|--------|--------|
| **Z** | Master reduction: $\mathcal I/\kappa=\sum_{\sigma=\pm}\int_0^{z_\sigma}\Phi(z)P_\sigma(z)^{-1/2}dz$ with $P_\pm=(1\pm cz)(1\mp\varepsilon z)$ — **a single** variable, factored weight | **exact** |
| **W** | The weight $P_+^{-1/2}+P_-^{-1/2}$ is **increasing in $\beta_0$** at fixed $z$ on $[0,\frac34]$; hence bounded above by its value at $\varepsilon=0$ | **proved** |
| **W'** | Zone $\Omega\le3$: $\;U_A=2\bigl[\sqrt3\,W_1+\frac12W_2-3\cdot4^{-1/3}W_3\bigr]\le2{,}1536$, with $W_1=\ln\frac{\sqrt3+\sqrt7}2+\frac\pi3$, $W_2=\frac{\sqrt7-1}2$ (exact closed forms) | **proved** |
| **$\Lambda$** | Zone $\Omega\ge3$: $\int z^{-1}P_\pm^{-1/2}=\ln\frac{4S_\pm^2}3$ **exact**, $S_\pm^2=2\pm\frac34\beta_0+2\sqrt{P_\pm(\frac34)}$, and $\Lambda_{\log}\le\ln\frac{256}9$ | **proved** |
| **U** | $\displaystyle\sup_{0<\varepsilon\le\frac12}\frac{\mathcal I}\kappa\ \le\ 2{,}1536+1{,}6434=3{,}7969\ <\ \frac{19}5$ | **proved** |
| **$\Lambda_{\mathrm{corde}}$** | $\Upsilon_{1/3}(\varepsilon)=\Lambda(\varepsilon)+\Lambda(1-\varepsilon)$ with $\Lambda(a)\le a^{1/6}B(\frac12,\frac23)+\frac12a^{7/6}B(\frac32,\frac23)+\mu(a)a^{13/6}B(\frac52,\frac23)$ | **proved** |
| **A1** | Audit: Th. C, Th. D, Th. E, Lemma E, Th. M and the Cauchy–Schwarz step of M$_A$ are **correct** | **verified** |
| **F** | $(\star)$ is obtained on **all** $(0,\frac12]$: V1 on $(0,\frac15]$, chord on $[\frac15,\frac12]$; max ratio $0{,}885$ | **proved** (mod. V2, V3) |

---

### 1. Master reduction: one variable, a factored weight

Reminders. $\Omega=\frac{\lvert\Pi\rvert}{\kappa^2}$, $\kappa^2=\varepsilon(1-\varepsilon)$,
$\beta_0=1-2\varepsilon$, $c:=1-\varepsilon$, and (Th. G of Part III)
$$
Q(\kappa)=\frac{\mathcal I}\kappa,
\qquad
\mathcal I:=\int_0^\pi\frac{\mathcal N(\Omega)}{\Omega^{1/3}}\,d\phi ,
\qquad
\text{target }(\star):\quad
\frac{\mathcal I}\kappa\ <\ \frac32\,\frac{\Delta_G}{\kappa^{1/3}}.
$$
Lemma A gives $\lvert\Pi\rvert=2\lvert\cos\phi+\beta_0\rvert$; with $\phi=2\theta$ and $x=\sin^2\theta$ (then
$x\mapsto1-x$, which leaves $\frac{dx}{\sqrt{x(1-x)}}$ invariant),
$$
\Omega=\frac{4\lvert x-\varepsilon\rvert}{\kappa^2},
\qquad
d\phi=\frac{dx}{\sqrt{x(1-x)}},
\qquad
\frac{\mathcal I}\kappa
=\frac1\kappa\int_0^1\frac{\mathcal N(\Omega)}{\Omega^{1/3}}
\frac{dx}{\sqrt{x(1-x)}}.
$$

**Theorem Z (exact reduction).** Set $z:=\dfrac{\lvert x-\varepsilon\rvert}{\kappa^2}$ (hence
$\Omega=4z$) and
$$
P_\pm(z):=1\pm\beta_0z-\kappa^2z^2.
$$
Then $P_+(z)=(1+cz)(1-\varepsilon z)$, $P_-(z)=(1-cz)(1+\varepsilon z)$, the two branches
$x=\varepsilon\pm\kappa^2z$ have domains respectively $z\in[0,z_+]$, $z_+=\frac1\varepsilon$,
and $z\in[0,z_-]$, $z_-=\frac1c$, and
$$
\frac{\mathcal I}\kappa
=\sum_{\sigma=\pm}\int_0^{z_\sigma}
\frac{\Phi(z)}{\sqrt{P_\sigma(z)}}\,dz,
$$
where $\Phi(z)$ is given by:

- if $0<z\le\frac34$:
  $$
  \Phi(z)=\sqrt3\,z^{-1/2}+\frac12-3\cdot4^{-1/3}z^{-1/3} ;
  $$
- if $z\ge\frac34$:
  $$
  \Phi(z)=\frac3{16}z^{-1}+\dfrac{7}{4^{7/3}}z^{-4/3} .
  $$

Moreover $\Phi>0$ on $(0,\frac34]$.
*Proof.* (i) *Weight factorization.* With $x_\sigma=\varepsilon+\sigma\kappa^2z$,
$$
x_\sigma(1-x_\sigma)
=(\varepsilon+\sigma\kappa^2z)(1-\varepsilon-\sigma\kappa^2z)
=\varepsilon(1-\varepsilon)+\sigma\kappa^2z(1-\varepsilon)-\sigma\varepsilon\kappa^2z-\kappa^4z^2
=\kappa^2\bigl[1+\sigma\beta_0z-\kappa^2z^2\bigr],
$$
i.e., $x_\sigma(1-x_\sigma)=\kappa^2P_\sigma(z)$. The factorizations can be read by expanding:
$(1+cz)(1-\varepsilon z)=1+(c-\varepsilon)z-\varepsilon cz^2=1+\beta_0z-\kappa^2z^2$, and similarly
for $P_-$. The positive roots are thus $z_+=\frac1\varepsilon$ (vanishing of
$1-\varepsilon z$) and $z_-=\frac1c$; they correspond exactly to $x_+=1$ and $x_-=0$, i.e.,
the two boundaries of the integral in $x$. Finally $dx=\kappa^2dz$ on each branch, hence
$$
\frac1\kappa\cdot\frac{dx}{\sqrt{x(1-x)}}
=\frac1\kappa\cdot\frac{\kappa^2dz}{\kappa\sqrt{P_\sigma}}
=\frac{dz}{\sqrt{P_\sigma(z)}} :
$$
**the factor $\frac1\kappa$ disappears**, which is the structural reason why
$\mathcal I/\kappa$ is nearly constant in $\varepsilon$.

(ii) *The integrand.* With $\Omega=4z$ and $\mathcal N=\mathcal N_A$ on $\{\Omega\le3\}$
($z\le\frac34$), $\mathcal N=\mathcal N_B$ on $\{\Omega\ge3\}$:
$$
\mathcal N_A\Omega^{-1/3}
=2\sqrt3\,\Omega^{-1/2}+\tfrac12-3\Omega^{-1/3}
=\sqrt3z^{-1/2}+\tfrac12-3\cdot4^{-1/3}z^{-1/3},
$$
$$
\mathcal N_B\Omega^{-1/3}
=\tfrac34\Omega^{-1}+\tfrac74\Omega^{-4/3}
=\tfrac3{16}z^{-1}+\tfrac7{4^{7/3}}z^{-4/3}.
$$
(The region $\Omega\le3$ is indeed contained in both domains: $\frac34<1\le z_\pm$.)

(iii) *Positivity of $\Phi$ on $(0,\frac34]$.* $z^{1/2}\Phi(z)=\sqrt3+\frac12\sqrt z-3\cdot4^{-1/3}z^{1/6}$
has derivative $\frac14z^{-1/2}-\frac{3}{6}4^{-1/3}z^{-5/6} =z^{-5/6}\bigl(\frac14z^{1/3}-\frac12 4^{-1/3}\bigr)$, negative for $z^{1/3}<2\cdot4^{-1/3}$,
i.e., $z<2$: the function decreases on $(0,\frac34]$ and attains its minimum there
$\sqrt3+\frac{\sqrt3}4-3\cdot4^{-1/3}(\frac34)^{1/6}=0{,}36365\ldots>0$. $\square$

**Remark.** $\Phi$ is not continuous at $z=\frac34$ (the upper bound switches from $\mathcal N_A$ to
$\mathcal N_B$); this is irrelevant, the two pieces are integrated separately.


---

### 2. Region $\Omega\le3$: the weight is maximal at $\varepsilon=0$

This is the new technical point. Set, for $z\in[0,\frac34]$,
$$\widehat w(z):=\frac12\Bigl[P_+(z)^{-1/2}+P_-(z)^{-1/2}\Bigr],\qquad
\widehat w(0)=1 .$$
Since $\beta_0^2+4\kappa^2=1$ (Lemma 1.1), we can view $\widehat w$ as a function of
$\beta:=\beta_0\in[0,1]$ alone, via $\kappa^2=\frac{1-\beta^2}4$:
$$P_\pm(z)=1\pm\beta z-\tfrac{1-\beta^2}4z^2 .$$

**Lemma W (monotonicity of the weight).** For every $z\in(0,\frac34]$, the function
$\beta\mapsto\widehat w(z)$ is **strictly increasing** on $[0,1]$. In particular
$$
\widehat w(z)\ \le\ \widehat w_1(z)
:=\frac12\Bigl[(1+z)^{-1/2}+(1-z)^{-1/2}\Bigr]
$$
(value at $\beta=1$, i.e., $\varepsilon\to0$), and $\widehat w\ge(1-\kappa^2z^2)^{-1/2}\ge1$.

*Proof.* First $P_-\ge1-z\ge\frac14>0$: indeed
$\partial_\beta P_-=-z+\frac{\beta z^2}2=-z\bigl(1-\frac{\beta z}2\bigr)<0$ because
$\frac{\beta z}2\le\frac38<1$, so $P_-$ is minimal at $\beta=1$, where it equals $1-z$. Similarly
$\partial_\beta P_+=z+\frac{\beta z^2}{2}>0$, hence $P_+\ge P_+|_{\beta=0}=1-\frac{z^2}4>0$.

Next
$$\partial_\beta\widehat w=-\frac14\Bigl[P_+^{-3/2}\bigl(z+\tfrac{\beta z^2}2\bigr)
+P_-^{-3/2}\bigl(\tfrac{\beta z^2}2-z\bigr)\Bigr]
=\frac z4\Bigl[\bigl(P_-^{-3/2}-P_+^{-3/2}\bigr)
-\frac{\beta z}2\bigl(P_+^{-3/2}+P_-^{-3/2}\bigr)\Bigr].$$
Set $r:=\frac{P_-}{P_+}\in(0,1]$ and $\rho:=r^{3/2}$. After division by $P_-^{-3/2}>0$, the
required positivity becomes
$$1-\rho\ \ge\ \frac{\beta z}2\,(1+\rho)
\qquad\Longleftrightarrow\qquad \frac{1-\rho}{1+\rho}\ \ge\ \frac{\beta z}2 .$$
Now, denoting $B:=\kappa^2z^2\in[0,1)$,
$$\frac{1-r}{1+r}=\frac{P_+-P_-}{P_++P_-}=\frac{2\beta z}{2(1-B)}=\frac{\beta z}{1-B}\ \ge\ \beta z,$$
and since $\rho=r^{3/2}\le r$ for $r\in(0,1]$, the function $t\mapsto\frac{1-t}{1+t}$ being
decreasing,
$$\frac{1-\rho}{1+\rho}\ \ge\ \frac{1-r}{1+r}\ \ge\ \beta z\ >\ \frac{\beta z}2 .$$
Hence $\partial_\beta\widehat w>0$ (for $\beta>0$; at $\beta=0$ the derivative is zero by
parity). The lower bound $\widehat w\ge\bigl(\frac{P_++P_-}2\bigr)^{-1/2}=(1-\kappa^2z^2)^{-1/2}$
is the convexity of $u\mapsto u^{-1/2}$. $\square$

*This is exactly the "weight envelope without $\kappa$" required in point (b) of §8.1 of
Part III, and it is optimal: equality holds as $\varepsilon\to0$.*

#### 2.1 The three quadratures $W_1,W_2,W_3$

By Theorem Z, $\Phi\ge0$ on $(0,\frac34]$ and Lemma W,
$$\frac{\mathcal I_A}\kappa=2\int_0^{3/4}\Phi(z)\,\widehat w(z)\,dz
\ \le\ 2\int_0^{3/4}\Phi(z)\,\widehat w_1(z)\,dz
=2\Bigl[\sqrt3\,W_1+\tfrac12W_2-3\cdot4^{-1/3}W_3\Bigr],$$
$$W_1:=\int_0^{3/4}\!\!z^{-1/2}\widehat w_1,\qquad
W_2:=\int_0^{3/4}\!\!\widehat w_1,\qquad
W_3:=\int_0^{3/4}\!\!z^{-1/3}\widehat w_1 .$$
**Important:** we bound the weight in the **entire** integrand (allowed since $\Phi\ge0$); it
then only remains to evaluate three integrals of the *explicit* function $\widehat w_1$ — the
negative term requires a **lower bound** for $W_3$, which is a lower bound of a known
integral, not of a weight.

> **Theorem W (closed forms).**

$$\boxed{\ W_1=\ln\frac{\sqrt3+\sqrt7}2+\frac\pi3=1{,}8306541\ldots,\qquad
W_2=\frac{\sqrt7-1}2=0{,}8228757\ldots\ }$$
and, for any $K\ge0$,
$$W_3\ \ge\ \sum_{k=0}^{K}\binom{4k}{2k}4^{-2k}\,\frac{(3/4)^{2k+2/3}}{2k+\frac23}
\qquad(\text{lower bound, all terms being}\ \ge0).$$
With $K=4$: $W_3\ge1{,}3256676$. Consequently
$$\boxed{\ \frac{\mathcal I_A}\kappa\ \le\ U_A:=2\Bigl[\sqrt3\,W_1+\frac{\sqrt7-1}4
-3\cdot4^{-1/3}\cdot1{,}3256676\Bigr]=2{,}153541\ldots\ <\ 2{,}1536 .\ }$$

*Proof.* For $W_1$, two elementary antiderivatives:
$$\int_0^{a}\frac{dz}{\sqrt{z(1+z)}}=2\ln\bigl(\sqrt a+\sqrt{1+a}\bigr),\qquad
\int_0^{a}\frac{dz}{\sqrt{z(1-z)}}=2\arcsin\sqrt a .$$
At $a=\frac34$: $2\ln\frac{\sqrt3+\sqrt7}2$ and $2\arcsin\frac{\sqrt3}2=\frac{2\pi}3$; the
half-sum gives $W_1$. For $W_2$:
$\int_0^{3/4}(1\pm z)^{-1/2}dz=\pm2\bigl[(1\pm\frac34)^{1/2}-1\bigr]$, i.e.,
$2(\frac{\sqrt7}2-1)$ and $2(1-\frac12)$; the half-sum equals
$\frac{\sqrt7}2-1+\frac12=\frac{\sqrt7-1}2$.

For $W_3$: the binomial expansion $(1\mp z)^{-1/2}=\sum_{n\ge0}\binom{2n}n\frac{(\pm z)^n}{4^n}$
(convergent for $|z|<1$) gives, after half-sum, the series **with all terms positive**
$$\widehat w_1(z)=\sum_{k\ge0}\binom{4k}{2k}\frac{z^{2k}}{4^{2k}}
=1+\frac38z^2+\frac{70}{256}z^4+\frac{924}{4096}z^6+\cdots$$
Any partial sum is a lower bound on $[0,\frac34]$, and
$\int_0^{3/4}z^{2k-1/3}dz=\frac{(3/4)^{2k+2/3}}{2k+2/3}$. $\square$

*Quality.* $2\int_0^{3/4}\Phi\widehat w_1=2{,}148308$ (exact value of $\mathcal I_A/\kappa$ as
$\varepsilon\to0$): the series truncation costs $0{,}24\%$. At the other end,
$\mathcal I_A/\kappa=2{,}090690$ at $\varepsilon=\frac12$: Lemma W costs $3{,}0\%$ at worst.

---

### 3. Region $\Omega\ge3$: $\Lambda_1$ exact, $\Lambda_2$ bounded above

Here $z\ge\frac34$ and $\Phi(z)=\frac3{16}z^{-1}+\frac7{4^{7/3}}z^{-4/3}$.

> **Theorem $\Lambda$ (closed form of the logarithmic quadrature).** For $P(z)=1+bz-\kappa^2z^2$
> with $P(0)=1$, an antiderivative of $\frac1{z\sqrt{P}}$ is

$$\mathcal F(z)=\ln\frac{z}{2+bz+2\sqrt{P(z)}} .$$

> In particular, with $S_\pm^2:=2\pm\frac34\beta_0+2\sqrt{P_\pm(\frac34)}$ and
$P_\pm(\frac34)=1\pm\frac34\beta_0-\frac9{16}\kappa^2$:

$$\boxed{\ \int_{3/4}^{z_\pm}\frac{dz}{z\sqrt{P_\pm(z)}}=\ln\frac{4S_\pm^2}{3},\qquad
\Lambda_{\log}:=\sum_\pm\int_{3/4}^{z_\pm}\frac{dz}{z\sqrt{P_\pm}}
=\ln\frac{16\,S_+^2S_-^2}{9}\ }$$
and $S_\pm^2=2\pm\frac34\beta_0+\sqrt{4\pm3\beta_0-\frac94\kappa^2}$ (explicit algebraic
forms in $\beta_0$ alone, via $\kappa^2=\frac{1-\beta_0^2}4$).
$$

*Proof.* Direct differentiation; the model case $\kappa=0$, $b=1$ suffices to fix the
signs and is verified with $w=\sqrt{1+z}$:
$\mathcal F=\ln z-2\ln(1+w)$, $\mathcal F'=\frac1z-\frac1{w(1+w)} =\frac{w(1+w)-(w^2-1)}{z\,w(1+w)}=\frac{1}{z\,w}$. The general case is the same computation
(the standard formula $\int\frac{dx}{x\sqrt{a+bx+cx^2}} =-\frac1{\sqrt a}\ln\bigl|\frac{2a+bx+2\sqrt a\sqrt{a+bx+cx^2}}x\bigr|$ with $a=1$).

At the right endpoint, $P_+(z_+)=0$ and $z_+=\frac1\varepsilon$ give
$\mathcal F(z_+)=\ln\frac{1/\varepsilon}{2+\beta_0/\varepsilon}=-\ln(2\varepsilon+\beta_0)=-\ln1=0$
(since $\beta_0=1-2\varepsilon$); similarly for the $-$ branch:
$-\ln(2c-\beta_0)=-\ln1=0$. At $z=\frac34$,
$\mathcal F(\frac34)=\ln\frac{3/4}{S_\pm^2}$, hence the integral $=\ln\frac{4S_\pm^2}3$.
Finally $2\sqrt{P_\pm(\frac34)}=\sqrt{4\pm3\beta_0-\frac94\kappa^2}$. $\square$

*(Cross-check: $\Lambda_{\log}(\beta_0=1)=\ln\frac{16\cdot(2{,}75+\sqrt7)\cdot2{,}25}9 =3{,}0719$, exactly the value $\Lambda_1$ tabulated at $\varepsilon=10^{-6}$ in §5 of
Part IV.)*

> **Lemma S (uniform bound).** For all $\beta_0\in[0,1]$: $S_+^2S_-^2\le16$, and even
$S_+^2S_-^2\le9$ for $\beta_0\ge1/2$. Consequently,
$S_+^2S_-^2\le16$ gives an upper bound by $\ln\frac{256}{9}=3{,}347\,$; we do not use it
here, because we need a bound <3.1. We need a finer lower bound for the second
term, obtained via a bound on $\kappa$.
$$
\Lambda_{\log}\ \le\ \ln\frac{256}9=3{,}3479529\ldots
$$

*Proof.* Set $u:=\frac34\beta_0\in[0,\frac34]$. Since $\kappa^2\ge0$,
$$S_\pm^2=2\pm u+2\sqrt{1\pm u-\tfrac9{16}\kappa^2}\ \le\ 2\pm u+2\sqrt{1\pm u}
=\bigl(1+\sqrt{1\pm u}\bigr)^2 .$$
Therefore
$$S_+^2S_-^2\le\Bigl[\bigl(1+\sqrt{1+u}\bigr)\bigl(1+\sqrt{1-u}\bigr)\Bigr]^2
=\Bigl[1+\sqrt{1+u}+\sqrt{1-u}+\sqrt{1-u^2}\Bigr]^2\le\bigl[1+2+1\bigr]^2=16,$$
because $\sqrt{1+u}+\sqrt{1-u}\le2$ (concavity of $\sqrt\cdot$) and $\sqrt{1-u^2}\le1$. $\square$

> **Corollary $\Lambda_2$.** For $z\ge\frac34$ we have $z^{-1/3}\le(\frac43)^{1/3}$, hence $z^{-4/3}\le(\frac43)^{1/3}z^{-1}$ and

$$\frac{\mathcal I_B}\kappa\ \le\ \Bigl[\frac3{16}+\frac7{4^{7/3}}\Bigl(\frac43\Bigr)^{1/3}\Bigr]
\Lambda_{\log}
=\frac{3+7\cdot3^{-1/3}}{16}\,\Lambda_{\log}
\ \le\ 0{,}4908456\times3{,}3479529\ <\ 1{,}6434 .$$
(We used $\frac{7}{4^{7/3}}(\frac43)^{1/3}=\frac7{16\cdot3^{1/3}}$.)

#### 3.1 The uniform bound

> **Theorem U.** For all $\varepsilon\in(0,\frac12]$,

$$\boxed{\ \frac{\mathcal I}\kappa\ \le\ U_A+U_B\ \le\ 2{,}1536+1{,}6434=3{,}7970\ <\ \frac{19}5=3{,}80\ }$$

*Proof.* Sum of Theorem W and Corollary $\Lambda_2$, both uniform in $\varepsilon$. $\square$

**Where the margin goes.** The exact value of $\mathcal I/\kappa$ increases from $3{,}3768$ ($\varepsilon\to0$) to $3{,}5174$ ($\varepsilon=\frac12$): the bound $3{,}797$ costs $8\%$ at worst, entirely due to Lemma W (zone A, $8\%$) and to $z^{-1/3}\le(\frac43)^{1/3}$ (zone B, $+43\%$ on a term that weighs $17\%$). By keeping the unestimated closed forms (i.e. exact $\Lambda_{\log}(\beta_0)$ and an additional split at $z=3$ of the $+$ branch, where $\int_3^{z_+}\frac{dz}{z\sqrt{P_+}}=\ln\frac{2+3\beta_0+2\sqrt{1+3\beta_0-9\kappa^2}}3$), we obtain $\sup_\varepsilon(\cdot)=3{,}7604$ — unnecessary here.

---

### 4. Lower bound of $\Delta_G$ by chords

#### 4.2 The decomposition $\Upsilon=\Lambda(\varepsilon)+\Lambda(1-\varepsilon)$

By Theorem E, $G=2^{1/3}\Upsilon_{1/3}(\varepsilon)$ and $L_0=2^{1/3}B(\frac16,\frac12)$, so **lower bounding $\Delta_G$ is exactly equivalent to upper bounding $\Upsilon_{1/3}$**:
$$\Delta_G=2^{1/3}\Bigl[B\bigl(\tfrac16,\tfrac12\bigr)-\Upsilon_{1/3}(\varepsilon)\Bigr],
\qquad
\Upsilon_{1/3}(\varepsilon)=\int_0^1\frac{|x-\varepsilon|^{-1/3}}{\sqrt{x(1-x)}}dx .$$
By cutting at $x=\varepsilon$ and setting $y=1-x$ on the right half:
$$\boxed{\ \Upsilon_{1/3}(\varepsilon)=\Lambda(\varepsilon)+\Lambda(1-\varepsilon),\qquad
\Lambda(a):=\int_0^a\frac{(a-x)^{-1/3}}{\sqrt{x}\sqrt{1-x}}\,dx\ }$$
(the symmetry $\varepsilon\mapsto1-\varepsilon$ is manifest, as it should be).

> **Chord lemma.** For $a\in(0,1)$ and $x\in[0,a]$,

$$(1-x)^{-1/2}\ \le\ 1+\frac x2+\mu(a)\,x^2,\qquad
\mu(a):=\frac{(1-a)^{-1/2}-1-\frac a2}{a^2} .$$

*Proof.* $f(x):=(1-x)^{-1/2}-1-\frac x2=\sum_{k\ge2}b_kx^k$ with $b_k=\binom{2k}k4^{-k}>0$. Hence $\frac{f(x)}{x^2}=\sum_{k\ge2}b_kx^{k-2}$ is increasing on $[0,a]$, whence $f(x)\le\frac{f(a)}{a^2}x^2=\mu(a)x^2$. $\square$

> **Theorem $\Lambda_{\mathrm{chord}}$.** For all $a\in(0,1)$,

$$\boxed{\ \Lambda(a)\ \le\ a^{1/6}B\bigl(\tfrac12,\tfrac23\bigr)
+\tfrac12\,a^{7/6}B\bigl(\tfrac32,\tfrac23\bigr)
+\mu(a)\,a^{13/6}B\bigl(\tfrac52,\tfrac23\bigr)\ }$$
with $B(\frac12,\frac23)=2{,}5871096$, $B(\frac32,\frac23)=1{,}1087612$, $B(\frac52,\frac23)=0{,}7676039$.

*Proof.* Chord lemma, then $x=au$ in
$$\int_0^a(a-x)^{-1/3}x^{n-1/2}dx=a^{n+1/6}B\bigl(n+\tfrac12,\tfrac23\bigr),
\qquad n=0,1,2 . \square$$

*Quality.* $\Lambda(\frac12)\le2{,}66410$ vs. exact $2{,}64996$ ($0{,}5\%$); $\Lambda(\frac34)\le3{,}31961$ vs. $3{,}20291$ ($3{,}6\%$). The bound degrades as $a\to1$ (the factor $\mu$ blows up), which is irrelevant: it is used only for $\varepsilon\ge\frac15$, i.e. $a\le\frac45$.

> **Corollary $\Delta_G^{\mathrm{chord}}$.** For $\varepsilon\in[\frac15,\frac12]$,

$$\Delta_G\ \ge\ 2^{1/3}\Bigl[B\bigl(\tfrac16,\tfrac12\bigr)
-\Lambda^\sharp(\varepsilon)-\Lambda^\sharp(1-\varepsilon)\Bigr]=:\Delta_G^\flat(\varepsilon),$$
where $\Lambda^\sharp$ is the right-hand side of Theorem $\Lambda_{\mathrm{chord}}$. Values:

| $\varepsilon$ | $0{,}20$ | $0{,}25$ | $0{,}30$ | $0{,}35$ | $0{,}40$ | $0{,}45$ | $0{,}50$ |
|---|---|---|---|---|---|---|---|
| $\Delta_G^\flat$ | $2{,}1089$ | $2{,}2488$ | $2{,}3399$ | $2{,}4000$ | $2{,}4383$ | $2{,}4597$ | $2{,}4666$ |
| $\Delta_G$ exact | $2{,}3402$ | $2{,}3970$ | $2{,}4381$ | $2{,}4674$ | $2{,}4871$ | $2{,}4985$ | $2{,}5022$ |

(at $\varepsilon=\frac12$ the exact value is $\Delta_G(\tfrac12)=2^{1/3}B(\tfrac16,\tfrac12)-2^{2/3}B(\tfrac13,\tfrac12)=2{,}502248$: closed form obtained at $\theta_0=\frac\pi4$, where $|x-\frac12|=\frac12|\cos2\theta|$ gives $\Upsilon_{1/3}(\frac12)=2\cdot2^{1/3}\!\int_0^{\pi/2}\!|\cos2\theta|^{-1/3}d\theta =2^{1/3}B(\frac13,\tfrac12)$.)

---

### 5. Audit of Theorems C, D, E and Lemma E

Each statement has been rewritten and rechecked line by line. Result: **no error of type M$_A$**, but **an illegitimate dependence** in a later document.

**Lemma E** ($\sqrt{1+s}\le1+\frac s2-\frac{s^2}8+\frac{s^3}{16}$, $s\ge-1$) — **correct.** Recalculation: $g'=\frac12-\frac s4+\frac{3s^2}{16}-\frac12(1+s)^{-1/2}$, $g''=-\frac14+\frac{3s}8+\frac14(1+s)^{-3/2}$, $g'''=\frac38\bigl(1-(1+s)^{-5/2}\bigr)$ of the sign of $s$; hence $g''\ge g''(0)=0$, then $g'(0)=0$ and $g\ge g(0)=0$. The argument is valid **including** at $s\to-1^+$ (where $g\to\frac{16-8-2-1}{16}>0$).

**Theorem C** (Cardan–Chebyshev) — **correct.** $x_j=\omega^jP+\omega^{-j}Q$ satisfies $x_j^3=P^3+Q^3+3PQx_j=1+3\gamma x_j$; $|x_j|^2=|P|^2+|Q|^2+2\mathrm{Re}(\omega^{2j}P\bar Q) =a+\rho\cos(\psi+\frac{4\pi j}3)$ and $\{\frac{4\pi j}3\}=\{\frac{2\pi j}3\}\pmod{2\pi}$; the three moments $\sum m_j=0$, $\sum m_j^2=\frac32$, $\sum m_j^3=\frac34\cos3\psi$ are exact; $a\ge2|P||Q|=\rho$ (AM–GM) ensures $1+s_j\ge0$.

**Theorem D** (upper bound of the defect) — **correct.** Substituting Lemma E with $s_j=\frac{\rho m_j}a$ indeed gives $\Sigma\le3\sqrt a-\frac{3\rho^2}{16a^{3/2}}+\frac{3\rho^3\cos3\psi}{64a^{5/2}}$, i.e. with $\rho=2g$ the announced coefficients $\frac34$ and $\frac38$. The two bounds for $a$ are correct: $|P|^3\le\frac{1+\sqrt{1+4g^3}}2=p_3$ and $|P|^3\ge\frac12$ (because $\mathrm{Re}\sqrt{1-4\zeta}\ge0$), hence $a\ge|P|^2\ge2^{-2/3}$ and $a\ge2g$; the monotonicity $\xi\mapsto\xi+\frac{g^2}\xi$ for $\xi\ge g$ gives $a\le\bar a=p_3^{2/3}+g^2p_3^{-2/3}$. Finally the first two terms increase in $a$ (derivative $\frac32a^{-1/2}+\frac98g^2a^{-5/2}>0$) and the third decreases, which justifies $\mathcal S^\sharp$.
*Consistency:* $\bar a=p_3^{2/3}+g^2p_3^{-2/3}$ **is exactly** the $A^\sharp=m^2+n^2$ of the rational parametrization in §2.2 of Part V (with $\xi_+=p_3^{2/3}$): V2 and V3 therefore rely on the same object, with no divergence in definition. The $\underline a$ of Theorem D ($\max(2^{-2/3},2g)$) is **weaker** than the exact minimum $a_{\min}$ established in §3.1 of Part V — so V3, proved with $a_{\min}$, implies the version of Theorem D.

**Theorem E** (closed form of $G$) — **correct.** $|\Pi|=2|\cos\phi+\beta_0|$, $\phi=2\theta$, $x=\sin^2\theta$ give $|\cos\phi+\beta_0|=2|k-x|$ with $k=\frac{1+\beta_0}2=1-\varepsilon$ and $d\phi=\frac{dx}{\sqrt{x(1-x)}}$, hence $G=2^{1/3}\Upsilon_{1/3}$. Independent check of the boundary value: Theorem E gives $G(0)=2\pi\frac{\Gamma(2/3)}{\Gamma(5/6)^2}$, and the direct calculation in §4.2 at $\theta_0=\frac\pi4$ gives $G(0)=2^{1/3}\Upsilon_{1/3}(\frac12) =2^{2/3}B(\frac13,\frac12)$; both equal $6{,}6774760\ldots$ — **two independent paths agree to 7 digits.**

**Theorem M** and the Cauchy–Schwarz step of **M$_A$** — **correct.** With $X=\max_j|x_j|$, $\sum|x_j|^2=3a$ and $\prod|x_j|=1$, the other two moduli $y,z$ satisfy $y^2+z^2=3a-X^2$, $yz=\frac1X$, hence $y+z=\sqrt{3a-X^2+\frac2X}$: exact identity. Then $X^2\ge\frac13\sum|x_j|^2=a$ gives $\Sigma^2\le2(X^2+3a-X^2+\frac2X)\le6a+\frac4{\sqrt a}$, and $a\mapsto6a+4a^{-1/2}$ increases from $a\ge3^{-2/3}=0{,}481$, which is satisfied ($a\ge2^{-2/3}=0{,}630$): the substitution $a\to A^\sharp$ is legitimate.

> **Conclusion of the audit.** The four targeted statements are correct. **The only flaw: no reliance on an unproven monotonicity.**

---

### 6. Final assembly: $(\star)$ on all $(0,\frac12]$
The target is $(\star)$: $\dfrac{\mathcal I}\kappa<\dfrac32\dfrac{\Delta_G}{\kappa^{1/3}}$,
with $\kappa^{1/3}=(\varepsilon(1-\varepsilon))^{1/6}$ and $U=3.80$ (Theorem U).

**Route 1 — $\varepsilon\in(0,\frac15]$ (V1).** Theorem $\Delta'$ and Proposition V1:
$\Delta_G\ge2^{1/3}\bigl[B(\frac12,\frac23)\varepsilon^{1/6}-d(\varepsilon)\varepsilon\bigr]$ with
$d=\frac{E^\sharp(\varepsilon)}{\varepsilon^{5/6}}-\frac25$, hence
$$\text{seuil}_1(\varepsilon)=\frac{3\cdot2^{1/3}}2\,
\frac{B(\frac12,\frac23)-d(\varepsilon)\varepsilon^{5/6}}{(1-\varepsilon)^{1/6}}.$$

**Route 2 — $\varepsilon\in(\frac15,\frac12]$ (cord).** Corollary $\Delta_G^{\mathrm{cord}}$:
$\text{seuil}_2(\varepsilon)=\frac32\Delta_G^\flat(\varepsilon)/\kappa^{1/3}$.
(At the cut $\varepsilon=\frac15$, Route 1 is retained; see the overlap check below.)

**Partition used in the proof** (no double counting):
Route 1 on $(0,\frac15]$, Route 2 on $(\frac15,\frac12]$. At the single cut
$\varepsilon=\frac15$ both lower bounds are available; the table below lists the
**retained** route only.

| $\varepsilon$ | retained route | seuil $(\star)$ | $U/$seuil | marge |
|---|---|---|---|---|
| $10^{-6}$ | V1 | $4.8893$ | $0.777$ | $22.3\%$ |
| $0.01$ | V1 | $4.8510$ | $0.783$ | $21.7\%$ |
| $0.05$ | V1 | $4.7417$ | $0.801$ | $19.9\%$ |
| $0.10$ | V1 | $4.6169$ | $0.823$ | $17.7\%$ |
| $0.15$ | V1 | $4.4902$ | $0.846$ | $15.4\%$ |
| $\frac15=0.20$ | V1 (retained at cut) | $4.3560$ | $0.872$ | $12.8\%$ |
| $0.25$ | cord | $4.4587$ | $0.852$ | $14.8\%$ |
| $0.30$ | cord | $4.5525$ | $0.835$ | $16.5\%$ |
| $0.35$ | cord | $4.6076$ | $0.825$ | $17.5\%$ |
| $0.40$ | cord | $4.6396$ | $0.819$ | $18.1\%$ |
| $0.45$ | cord | $4.6564$ | $0.816$ | $18.4\%$ |
| $0.50$ | cord | $4.6616$ | $0.815$ | $18.5\%$ |

**Overlap check at the cut (not a second table entry for the same claim).**
At $\varepsilon=\frac15$, the chord formula also gives
$\mathrm{seuil}_2\approx4.2933$ ($U/\mathrm{seuil}\approx0.885$, margin $\approx11.5\%$).
This is a **different** lower bound (chord vs V1), not a conflicting value of the
same quantity. Both exceed $U=3.80$; the retained closure uses the V1 row at
$\varepsilon=\frac15$ (margin $12.8\%$). The worst retained margin on the sample is
therefore **$12.8\%$** at the cut (not $11.5\%$).

> **Theorem (conditional on V2, V3).** For all $\varepsilon\in(0,\frac12]$,

$$\frac{\mathcal I}\kappa\ \le\ 3.80\ <\ \frac32\frac{\Delta_G}{\kappa^{1/3}},
\qquad\text{hence}\qquad D<\Delta_G,\qquad\text{hence}\qquad L(\kappa)<L_0,$$
and, by Theorem F (collapse of branches), $\ell(E(p))<L_0$ for **all** the critical-on-$E$ family in $d=3$, all branches included.

**Monotonicities used: none.** The chain no longer contains, at this stage, any sign of second derivative, nor any unproven monotonicity of $G$.

---

# Part VII — V2, V3 and bounding of constants — closure

## EHP $d=3$ — V2, V3 fully written, and elimination of all transcendental constants

*This document closes the last three points listed in §7 of Part VI:
**V2**, **V3**, and the **rational bounds** of the constants. Nothing here is numerical: every
final inequality is an inequality between **integers** or between explicit fractions. The scripts
`check_constantes.py`, `check_V123.py` serve only to re-read the printed decimals.*

---

### 0. The two statements, in full

**Framework (Theorem C).** The three roots of $x^3-3\gamma x-1=0$ are written
$x_j=\omega^jP+\omega^{-j}Q$, $\omega=e^{2i\pi/3}$, with
$$P^3+Q^3=1,\qquad PQ=\gamma,\qquad \zeta:=\gamma^3,\qquad
g:=|\gamma|,\qquad \sigma:=|\zeta|=g^3.$$
Set $\xi:=|P|^2$ (with the branch choice $|P|\ge|Q|$, i.e. $\operatorname{Re}w\ge0$ where
$w=\sqrt{1-4\zeta}$, $P^3=\frac{1+w}2$), then
$$a:=|P|^2+|Q|^2=\xi+\frac{g^2}\xi,\qquad \rho:=2|P||Q|=2g,\qquad
\Sigma:=\sum_{j=0}^2|x_j|.$$
The parameter $\Omega=g^{-3}$ splits the chain into two zones; the boundary is $\Omega=3$, i.e.
$g=3^{-1/3}$.

> **(V2) — zone $\Omega\le3$, i.e. $g\ge3^{-1/3}$.**

$$\Sigma\ \le\ \mathcal N_A:=2\sqrt{3g}+\frac1{2g}
\qquad\Bigl(=2\sqrt3\,\Omega^{-1/6}+\tfrac12\Omega^{1/3}\Bigr).$$

> **(V3) — zone $\Omega\ge3$, i.e. $0<g\le3^{-1/3}$.**

$$\Sigma-3\ \le\ \mathcal N_B:=\tfrac34g^2+\tfrac74g^3.$$

These are the only two inequalities required by the radial majorant $\Phi$ of Theorem Z;
$\mathcal N_A$ comes from Theorem M (Cauchy–Schwarz), $\mathcal N_B$ from Theorem D (Taylor
of order 3). Both involve **one** real variable, $g$, but the hidden unknown is the
**phase** of $\zeta$: it is this that must be eliminated, and this is the object of Lemma P.

---

### 1. Lemma P: the rational parametrization, and the dominant branch (final version)

**Lemma P.** Let $\sigma>0$ and let $p>0$ be the unique positive root of $\sigma=p(1+p)$
(i.e. $\sqrt{1+4\sigma}=1+2p$). Then, on the circle $\lvert\zeta\rvert=\sigma$:

1. $$\xi_+:=\max_{\lvert\zeta\rvert=\sigma}\xi=(1+p)^{2/3},$$
   attained at $\zeta=-\sigma$;

2. $\xi_-:=\min_{\lvert\zeta\rvert=\sigma}\xi$ is attained at $\zeta=+\sigma$, with
   - if $\sigma\le\frac14$ and $\sigma=q(1-q)$, $q\in[0,\frac12]$:
     $$\xi_-=(1-q)^{2/3};$$
   - if $\sigma\ge\frac14$:
     $$\xi_-=g;$$

3. $\xi_+\xi_-\ge g^2$, hence
   $$
   A^\sharp:=\max_{\lvert\zeta\rvert=\sigma}a
   =\xi_++\frac{g^2}{\xi_+}
   =(1+p)^{2/3}+p^{2/3}
   =m^2+n^2,
   $$
   with $m:=p^{1/3}$, $n:=(1+p)^{1/3}$, $n^3-m^3=1$ and $mn=g$;

4. setting $s:=A^\sharp+g=m^2+mn+n^2$ we have
   $$
   n-m=\frac1s,
   \qquad
   s^{-2}=A^\sharp-2g=s-3g,
   \qquad
   g=\frac{s^3-1}{3s^2},
   $$
   and $s\mapsto g$ is an increasing bijection from $(1,+\infty)$ onto $(0,+\infty)$.

*Proof.* Write $\zeta=\sigma e^{i\theta}$. Since $P^3=\frac{1+w}2$,
$$
\lvert P\rvert^6=\tfrac14\lvert1+w\rvert^2
=\tfrac14\bigl(1+\lvert1-4\zeta\rvert+2\operatorname{Re}w\bigr),
\qquad
\operatorname{Re}w
=\Bigl(\frac{\lvert1-4\zeta\rvert+1-4\operatorname{Re}\zeta}2\Bigr)^{1/2},
$$
(the second equality is the principal square root formula). Now
$\lvert1-4\zeta\rvert=\sqrt{1-8\sigma\cos\theta+16\sigma^2}$ and $1-4\operatorname{Re}\zeta=1-4\sigma\cos\theta$
are **both decreasing in $\cos\theta$**; hence $\lvert P\rvert$ is decreasing in $\cos\theta$:
maximum at $\theta=\pi$, minimum at $\theta=0$.

*(1)* At $\zeta=-\sigma$: $\lvert1-4\zeta\rvert=1+4\sigma$, $\operatorname{Re}w=\sqrt{1+4\sigma}$, hence
$\lvert1+w\rvert^2=\bigl(1+\sqrt{1+4\sigma}\bigr)^2$ and $\lvert P\rvert^3=\frac{1+\sqrt{1+4\sigma}}2=1+p$; thus
$\xi_+=(1+p)^{2/3}$.

*(2)* At $\zeta=+\sigma$: if $\sigma\le\frac14$, $w=\sqrt{1-4\sigma}=1-2q$ is real, $\lvert1+w\rvert=2(1-q)$,
$\lvert P\rvert^3=1-q$, $\xi_-=(1-q)^{2/3}$; if $\sigma\ge\frac14$, $w=i\sqrt{4\sigma-1}$, $\lvert1+w\rvert=2\sqrt\sigma$,
$\lvert P\rvert^3=\sqrt\sigma$, $\xi_-=\sigma^{1/3}=g$.

*(3)* $\xi\mapsto\xi+\frac{g^2}\xi$ decreases on $(0,g]$ and increases on $[g,\infty)$: its maximum on
$[\xi_-,\xi_+]$ is attained at an endpoint, and
$$
\xi_++\frac{g^2}{\xi_+}
\ \ge\
\xi_-+\frac{g^2}{\xi_-}
\iff
\xi_+-\xi_-\ge g^2\frac{\xi_+-\xi_-}{\xi_+\xi_-}
\iff
\xi_+\xi_-\ge g^2.
$$
Now, if $\sigma\ge\frac14$:
$\xi_+\xi_-=(1+p)^{2/3}g\ge g^2\iff(1+p)^2\ge p(1+p)\iff1+p\ge p$, true;
if $\sigma\le\frac14$:
$\xi_+\xi_-=\bigl((1+p)(1-q)\bigr)^{2/3}\ge g^2=\bigl(q(1-q)\bigr)^{2/3}
\iff(1-q)(1+p-q)\ge0$, true since $q\le\frac12$.
**The branch $\xi_+$ thus always dominates**, without case distinction
(§2.2 of Part V made an unnecessary case distinction, and there
erroneously wrote $\xi_-=2^{-2/3}$ for $\sigma\ge\frac14$; the conclusion, however, was
correct). Finally $\frac{g^2}{\xi_+}=\frac{(p(1+p))^{2/3}}{(1+p)^{2/3}}=p^{2/3}$, and
$m^3n^3=p(1+p)=\sigma=g^3$ gives $mn=g$, $n^3-m^3=1$.

*(4)* $(n-m)(n^2+nm+m^2)=n^3-m^3=1$ with $n^2+nm+m^2=A^\sharp+g=s$ gives $n-m=\frac1s$; then
$(n-m)^2=A^\sharp-2g$ and $A^\sharp=s-g$ give $s^{-2}=s-3g$, i.e. $3gs^2=s^3-1$. Finally
$\frac{dg}{ds}=\frac{3s^2\cdot3s^2-6s(s^3-1)}{9s^4}=\frac{3s^4+6s}{9s^4}>0$, $g(1^+)=0$,
$g(+\infty)=+\infty$. $\square$

**Remark (consistency with Theorem D).** The $\bar a=p_3^{2/3}+g^2p_3^{-2/3}$ of Theorem D,
with $p_3=\frac{1+\sqrt{1+4g^3}}2=1+p$, **is** exactly this $A^\sharp$: V2 and V3 work on
the same object.

---

### 2. V2: complete proof

#### 2.1 Reduction to an inequality in $s$

By Theorem M (audited, cf. Part VI §5):
$$\Sigma^2\le6a+\frac4{\sqrt a},$$
and $a\mapsto6a+4a^{-1/2}$ increases as soon as $a\ge3^{-2/3}$, which is given ($a\ge2^{-2/3}$); hence
$\Sigma^2\le6A^\sharp+4(A^\sharp)^{-1/2}$. It thus suffices to establish
$$6A^\sharp+\frac4{\sqrt{A^\sharp}}\ \le\ \mathcal N_A^2=\Bigl(2\sqrt{3g}+\frac1{2g}\Bigr)^2
=12g+\frac{2\sqrt3}{\sqrt g}+\frac1{4g^2}.$$
With $A^\sharp=s-g$ and $6A^\sharp-12g=6(A^\sharp-2g)=6s^{-2}$ (Lemma P (4)), this is exactly
$$\boxed{\;F:=\frac{2\sqrt3}{\sqrt g}+\frac1{4g^2}-\frac6{s^2}-\frac4{\sqrt{s-g}}\ \ge\ 0 .\;}$$

#### 2.2 Lemma W: $F$ is, up to a positive factor, a function of $w=s^{-3}$ alone

> **Lemma W.** Set $w:=s^{-3}\in(0,1)$. Then **identically** in $s>1$:

$$\frac{\sqrt g}{2\sqrt3}\,F\;=\;\mathcal C(w):=
1+\frac38\frac{\sqrt w}{(1-w)^{3/2}}-\sqrt{w(1-w)}-\frac2{\sqrt3}\sqrt{\frac{1-w}{2+w}}.$$
*Proof.* Two starting identities, consequences of $g=\frac{s^3-1}{3s^2}$:
$$g=\frac{s(1-w)}3,\qquad s-g=s-\frac{s(1-w)}3=\frac{s(2+w)}3,\qquad s=w^{-1/3}. \tag{2.1}$$
We multiply $F$ term by term by $\frac{\sqrt g}{2\sqrt3}$:

| term of $F$ | $\times\frac{\sqrt g}{2\sqrt3}$ | value |
|---|---|---|
| $2\sqrt3\,g^{-1/2}$ | — | $1$ |
| $\frac1{4}g^{-2}$ | $\frac1{8\sqrt3}g^{-3/2}$ | $\frac38\dfrac{\sqrt w}{(1-w)^{3/2}}$ |
| $-6s^{-2}$ | $-\sqrt3\,\dfrac{\sqrt g}{s^2}$ | $-\sqrt{w(1-w)}$ |
| $-4(s-g)^{-1/2}$ | $-\frac2{\sqrt3}\sqrt{\dfrac g{s-g}}$ | $-\frac2{\sqrt3}\sqrt{\dfrac{1-w}{2+w}}$ |

Detail of the last three lines, with (2.1):
$$g^{3/2}=\Bigl(\frac{s(1-w)}3\Bigr)^{3/2}=\frac{w^{-1/2}(1-w)^{3/2}}{3\sqrt3}
\ \Longrightarrow\ \frac1{8\sqrt3\,g^{3/2}}=\frac38\frac{\sqrt w}{(1-w)^{3/2}};$$
$$\frac{\sqrt g}{s^2}=\sqrt{\frac{s(1-w)}3}\;w^{2/3}=w^{-1/6}\sqrt{\frac{1-w}3}\;w^{2/3}
=\sqrt{\frac{w(1-w)}3}\ \Longrightarrow\ -\sqrt3\frac{\sqrt g}{s^2}=-\sqrt{w(1-w)};$$
$$\frac g{s-g}=\frac{s(1-w)/3}{s(2+w)/3}=\frac{1-w}{2+w}. \qquad\square$$

*(Check: both sides coincide to $10^{-10}$ at $w=10^{-2},\frac1{20},0.085092,\frac18,\frac14$ — `check_constantes.py`, but the proof above is an algebraic identity.)*

Since $\frac{\sqrt g}{2\sqrt3}>0$, **V2 $\iff\mathcal C(w)\ge0$** on the considered domain.

#### 2.3 The domain: $g\ge3^{-1/3}\Rightarrow w\le\frac14$

$s\mapsto g$ is increasing (Lemma P (4)), so $w=s^{-3}$ is **decreasing** in $g$. At
$s=4^{1/3}$:
$$g\bigl(4^{1/3}\bigr)=\frac{4-1}{3\cdot4^{2/3}}=4^{-2/3}=2^{-4/3}=0.39685\ldots$$
Thus
$$g\ \ge\ 2^{-4/3}\iff s\ge4^{1/3}\iff w\le\tfrac14,$$
and $2^{-4/3}<3^{-1/3}$ (since $2^{-4}=\frac1{16}<\frac13$). The zone $\Omega\le3$ is therefore
**strictly contained** in $\{w\le\frac14\}$.

#### 2.4 Proposition V2

> **Proposition V2.** For all $w\in[0,\frac14]$,

$$\mathcal C(w)\ \ge\ q(W),\qquad W:=\sqrt w,\qquad
q(W):=\Bigl(1-\sqrt{\tfrac23}\Bigr)-\tfrac58W+\tfrac34\sqrt{\tfrac23}\,W^2
-\tfrac38\sqrt{\tfrac23}\,W^4 ,$$
$q$ is strictly decreasing on $[0,\frac12]$, and
$$q\bigl(\tfrac12\bigr)=\frac{11}{16}-\frac{107}{384}\sqrt6\ >\ 0 .$$
Consequently $\mathcal C>0$ on $(0,\frac14]$: **V2 is true for all $g\ge2^{-4/3}$**, and therefore
in particular on the whole zone $\Omega\le3$ (i.e. $g\ge3^{-1/3}$), $g$ unbounded above.
$$

*Proof.* **(i) Lower bound for the two central terms.** $(1-w)^{-3/2}\ge1$ gives
$\frac38\sqrt w(1-w)^{-3/2}\ge\frac38W$; and $\sqrt{w(1-w)}\le\sqrt w=W$ gives
$-\sqrt{w(1-w)}\ge-W$. Together: $\frac38W-W=-\frac58W$.

**(ii) Upper bound for the square root term.** Let $f(w)=\frac{1-w}{2+w}$. We have
$$f(0)=\tfrac12,\qquad f'(w)=\frac{-3}{(2+w)^2},\quad f'(0)=-\tfrac34,\qquad
f''(w)=\frac6{(2+w)^3}\le\frac68=\tfrac34\quad(w\ge0).$$
Taylor–Lagrange to order 2:
$f(w)\le\frac12-\frac34w+\frac38w^2=\frac12\bigl(1-\frac32w+\frac34w^2\bigr)$. Then, with
$x:=\frac32w-\frac34w^2\in[0,2]$ for $w\in[0,\frac14]$ and the elementary inequality
$\sqrt{1-x}\le1-\frac x2$ (valid for $x\le2$, since $(1-\frac x2)^2=1-x+\frac{x^2}4\ge1-x$ and
$1-\frac x2\ge0$):
$$\sqrt{f(w)}\le\frac1{\sqrt2}\Bigl(1-\frac34w+\frac38w^2\Bigr)
\ \Longrightarrow\
-\frac2{\sqrt3}\sqrt{f(w)}\ \ge\ -\sqrt{\tfrac23}\Bigl(1-\frac34w+\frac38w^2\Bigr).$$
Adding (i) and (ii) and substituting $w=W^2$, we obtain $\mathcal C(w)\ge q(W)$.

**(iii) Monotonicity.** $q'(W)=-\frac58+\frac32\sqrt{\frac23}\,W(1-W^2)$ and
$\frac32\sqrt{\frac23}=\sqrt{\frac32}\cdot\ldots$; precisely
$\bigl(\frac32\sqrt{\frac23}\bigr)^2=\frac94\cdot\frac23=\frac32$, hence
$\frac32\sqrt{\frac23}=\sqrt{\frac32}<\frac54$ (since $\frac32<\frac{25}{16}$). Since
$W(1-W^2)\le W\le\frac12$ on $[0,\frac12]$:
$$q'(W)\ <\ -\frac58+\frac54\cdot\frac12=0 .$$

**(iv) Positivity at the boundary.** With $\sqrt{\frac23}=\frac{\sqrt6}3$:
$$q\bigl(\tfrac12\bigr)=1-\frac{\sqrt6}3-\frac5{16}+\frac{\sqrt6}{16}-\frac{\sqrt6}{128}
=\frac{11}{16}-\sqrt6\Bigl(\frac13-\frac1{16}+\frac1{128}\Bigr)
=\frac{11}{16}-\frac{107}{384}\sqrt6 ,$$
since $\frac13-\frac1{16}+\frac1{128}=\frac{128-24+3}{384}=\frac{107}{384}$. Finally
$$\frac{11}{16}>\frac{107}{384}\sqrt6
\iff \frac{11\cdot384}{16\cdot107}>\sqrt6
\iff \frac{264}{107}>\sqrt6
\iff 264^2>6\cdot107^2
\iff \mathbf{69696>68694}\ \checkmark$$
(inequality between integers; margin $1002$, i.e. $1.5\%$). $\square$

**Numerical consequences (optional).** On the actually used zone, $g\ge3^{-1/3}$
corresponds to $s\ge s_0=2.2745\ldots$, $w\le w_0=0.08510\ldots$, $W_0=0.2917\ldots$, and
$q(W_0)>\frac1{20}$: the real margin is twenty times that of the limiting case $w=\frac14$. One can
therefore move the frontier $\Omega=3$ up to $\Omega\approx16$ — unused reserve.

**Remark.** Proposition V2 is self-contained: it does not rely on an asymptotic
expansion of $\xi_+=g(1+\eta)$. The zone $\Omega\le3$ is covered because
$3^{-1/3}>2^{-4/3}$.

---

### 3. V3: complete proof

#### 3.1 The exact minimum of $a$, and $a_{\min}\ge1$

**Lemma $a_{\min}$.** On $|\zeta|=\sigma=g^3$:

- if $\sigma\le\frac14$ and $\sigma=q(1-q)$ with $q\in[0,\frac12]$:
  $$
  a_{\min}:=\min a=(1-q)^{2/3}+q^{2/3} ;
  $$
- if $\sigma\ge\frac14$:
  $$
  a_{\min}:=\min a=2g.
  $$

Moreover $a_{\min}\ge1$ on the whole zone $0<g\le3^{-1/3}$.

*Proof.* By Lemma P (2), $\xi$ ranges over $[\xi_-,\xi_+]$ and $\xi_-$ is attained at
$\zeta=+\sigma$. Since $\xi\mapsto\xi+\frac{g^2}\xi$ is increasing on $[g,+\infty)$ and
$$\sigma\le\tfrac14\ \Rightarrow\ \xi_-=(1-q)^{2/3}\ge2^{-2/3}\ge g
\quad(\text{since } g=\sigma^{1/3}\le4^{-1/3}=2^{-2/3}),$$
the minimum of $a$ is attained at $\xi_-$, and $\frac{g^2}{\xi_-}=\frac{(q(1-q))^{2/3}}{(1-q)^{2/3}} =q^{2/3}$. For $\sigma\ge\frac14$: $\xi_-=g$ and $a=g+\frac{g^2}g=2g$, which is the absolute minimum
of $\xi+\frac{g^2}\xi$ (AM–GM).

*Lower bound $a_{\min}\ge1$.* If $\sigma\ge\frac14$: $a_{\min}=2g\ge2\cdot4^{-1/3}=2^{1/3}>1$. If
$\sigma\le\frac14$: set $x:=2g^3=2\sigma\in[0,\frac12]$ and $\rho:=(1-x)^{2/3}$. From
$q(1-q)=\sigma$ and $q\le\frac12$ we get $q=\frac\sigma{1-q}\le2\sigma=x$, hence
$\rho\le(1-q)^{2/3}=\xi_-$; and $\rho\ge2^{-2/3}\ge g$, so by monotonicity
$$a_{\min}=\xi_-+\frac{g^2}{\xi_-}\ \ge\ \ell(g):=\rho+\frac{g^2}\rho .$$
Now $\ell(g)\ge1\iff\rho^2-\rho+g^2\ge0\iff g^2\ge\rho(1-\rho)$, and by finite increments
$1-(1-x)^{2/3}=\frac23\eta^{-1/3}x$ for some $\eta\in(1-x,1)$, hence
$$\rho(1-\rho)\le(1-x)^{2/3}\cdot\tfrac23x(1-x)^{-1/3}=\tfrac23x(1-x)^{1/3}\le\tfrac23x
=\tfrac43g^3\ \le\ g^2\quad\Bigl(g\le\tfrac34\Bigr),$$
and $3^{-1/3}<\frac34$ (since $\frac1{27}\cdot64=2.37>1$, i.e. $(\frac34)^3=\frac{27}{64}>\frac13$).
$\square$

*(The old lower bound $\underline a=\max(2^{-2/3},2g)$ of Theorem D is weaker: at $g=0.63$
it equals $0.98$ against $a_{\min}=1.26$. This loss made V3 tight to $7\%$; with
$a_{\min}$ the margin is $28\%$.)*

#### 3.2 Reduction of V3 to $\Xi(g)\le\frac34$

Theorem D gives (with $\rho=2g$, $\cos3\psi\le1$)
$$\Sigma\ \le\ 3\sqrt a-\frac34\frac{g^2}{a^{3/2}}+\frac38\frac{g^3}{a^{5/2}} .$$
The first two terms increase in $a$, the third decreases (Theorem D, audited); we therefore
inject $a\le\bar a$ into the first two and $a\ge a_{\min}$ into the third. Upper bound of $a$:
$$p\le\sigma=g^3\ \ (\text{since }\sigma=p(1+p)\ge p),\qquad
\xi_+=(1+p)^{2/3}\le(1+g^3)^{2/3}\le1+\tfrac23g^3,\qquad
\frac{g^2}{\xi_+}\le g^2\ (\xi_+\ge1),$$
hence
$$a\le\bar a\le1+u,\qquad u:=g^2v,\qquad v:=1+\tfrac23g .$$
With Lemma E ($\sqrt{1+u}\le1+\frac u2-\frac{u^2}8+\frac{u^3}{16}$):
$$\Sigma-3\ \le\ \frac32u-\frac38u^2+\frac3{16}u^3-\frac34\frac{g^2}{(1+u)^{3/2}}
+\frac38\frac{g^3}{a_{\min}^{5/2}} .$$
We divide the target $\Sigma-3\le\frac34g^2+\frac74g^3$ by $g^3$: with $u=g^2v$,
$$\frac{3u/2}{g^3}=\frac{3v}{2g},\quad \frac{-3u^2/8}{g^3}=-\frac38gv^2,\quad
\frac{3u^3/16}{g^3}=\frac3{16}g^3v^3,\quad
\frac{-\frac34g^2(1+u)^{-3/2}}{g^3}=-\frac3{4g}(1+u)^{-3/2},$$
and $\frac{3v}{2g}-\frac3{4g}=\frac3{4g}(2v-1)=\frac3{4g}\bigl(1+\tfrac43g\bigr)=\frac3{4g}+1$.
Thus
$$\boxed{\ \text{(V3)}\iff \Xi(g):=\frac3{4g}\Bigl[1-(1+u)^{-3/2}\Bigr]-\frac38gv^2
+\frac3{16}g^3v^3+\frac38a_{\min}^{-5/2}\ \le\ \frac34\ }$$
on $(0,3^{-1/3}]$. (The “$+1$” above is precisely what transforms the $\frac74$ from
$\mathcal N_B$ into $\frac34$.)

#### 3.3 Lemma R: an **exact rational** upper bound for $1-(1+u)^{-3/2}$

> **Lemma R.** For $0\le u<4$:

$$1-(1+u)^{-3/2}\ \le\ \frac{\frac32u}{1+\frac54u},$$

> and for $u\ge4$ the inequality is trivial (left-hand side $<1\le$ right-hand side).
*Proof.* For $u<4$, $1-\frac u4>0$ and
$$1-(1+u)^{-3/2}\le\frac{\frac32u}{1+\frac54u}
\iff (1+u)^{-3/2}\ge\frac{1-\frac u4}{1+\frac54u}
\iff (1+u)^{3/2}\Bigl(1-\frac u4\Bigr)\le1+\frac54u,$$
and, both sides being positive, we can square:
$$\Bigl(1+\frac54u\Bigr)^2-(1+u)^3\Bigl(1-\frac u4\Bigr)^2
=\underbrace{\Bigl(1+\frac52u+\frac{25}{16}u^2\Bigr)}_{}
-\underbrace{\Bigl(1+\frac52u+\frac{25}{16}u^2-\frac5{16}u^3-\frac5{16}u^4+\frac1{16}u^5\Bigr)}_{
\text{exact expansion}}
=\frac{u^3}{16}\bigl(5+5u-u^2\bigr),$$
which is $\ge0$ for $u\le\frac{5+3\sqrt5}2=5{,}854\ldots$, hence in particular for $u<4$.
$\square$

*(The central expansion is a polynomial identity: the coefficients of $(1+u)^3(1-\frac u4)^2$
are $1,\ \frac52,\ \frac1{16}-\frac32+3=\frac{25}{16},\ \frac3{16}-\frac32+1=-\frac5{16},\ \frac3{16}-\frac12=-\frac5{16},\ \frac1{16}$.)*

In our domain $u=g^2v\le(3^{-1/3})^2\bigl(1+\frac23\cdot3^{-1/3}\bigr)<0{,}704<4$ : Lemma R
applies, with a relative error $<2\%$.

#### 3.4 The polynomial $Z$

> **Proposition V3.** On $(0,3^{-1/3}]$,

$$\Xi(g)\ \le\ \frac38Z(g)+\frac38a_{\min}^{-5/2},\qquad
\boxed{\,Z(g)=2g+\frac23g^2-\frac{43}{36}g^3-\frac32g^4-g^5-\frac29g^6\,},$$
and $Z\le\frac{15}{16}$, $a_{\min}\ge1$, hence
$$\Xi\ \le\ \frac38\Bigl(\frac{15}{16}+1\Bigr)=\frac{93}{128}=0{,}7266\ldots\ <\ \frac34 .$$

*Proof.* **(a) Reduction to $Z$.** Lemma R gives
$$\frac3{4g}\bigl[1-(1+u)^{-3/2}\bigr]\le\frac3{4g}\cdot\frac{\frac32g^2v}{1+\frac54g^2v}
=\frac98\frac{gv}{1+\frac54g^2v},$$
hence
$$\Xi-\frac38a_{\min}^{-5/2}\ \le\ \frac38\Bigl[\frac{3gv}{1+\frac54g^2v}-gv^2
+\frac12g^3v^3\Bigr]
=\frac38\Bigl[\frac{gv\bigl(3-v-\frac54g^2v^2\bigr)}{1+\frac54g^2v}+\frac12g^3v^3\Bigr],$$
where we put $-gv^2$ over the common denominator. Since $3-v=2-\frac23g$, the numerator is
$$gv\Bigl(2-\frac23g-\frac54g^2v^2\Bigr)\ \ge\ 0\quad\text{on }(0,3^{-1/3}] :$$
indeed $2-\frac23g$ decreases and $g^2v^2$ increases, so the bracket decreases, and at $g=3^{-1/3}$ it
equals $0{,}2528\ldots\ge\frac14>0$. The numerator being $\ge0$ and the denominator $\ge1$, we can
**drop the denominator**:
$$\Xi-\frac38a_{\min}^{-5/2}\ \le\ \frac38\Bigl[gv\Bigl(2-\frac23g-\frac54g^2v^2\Bigr)
+\frac12g^3v^3\Bigr]=\frac38Z(g).$$
Expansion, with $v=1+\frac23g$:
$$gv\Bigl(2-\frac23g\Bigr)=g\Bigl(1+\frac23g\Bigr)\Bigl(2-\frac23g\Bigr)
=g\Bigl(2+\frac23g-\frac49g^2\Bigr)=2g+\frac23g^2-\frac49g^3,$$
$$-\frac54g^3v^3+\frac12g^3v^3=-\frac34g^3\Bigl(1+\frac23g\Bigr)^3
=-\frac34g^3-\frac32g^4-g^5-\frac29g^6,$$
and $-\frac49-\frac34=-\frac{16+27}{36}=-\frac{43}{36}$: we obtain exactly $Z$.

**(b) $Z\le\frac{15}{16}$.** Let $Z_5:=Z+\frac29g^6=2g+\frac23g^2-\frac{43}{36}g^3-\frac32g^4-g^5 \ \ge Z$ ; it suffices to bound $Z_5$.

*On $(0,\frac15]$ :* $Z_5\le2g+\frac23g^2\le\frac25+\frac2{75}=\frac{32}{75}=0{,}4267<\frac{15}{16}$.

*On $[\frac15,3^{-1/3}]$ :*
$$Z_5''(g)=\frac43-\frac{43}6g-18g^2-20g^3$$
is strictly decreasing and $Z_5''(\frac15)=\frac43-\frac{43}{30}-\frac{18}{25}-\frac{20}{125} =-\frac{49}{50}<0$ : hence $Z_5''<0$ on the whole interval and $Z_5$ is **concave** there, hence bounded above
by its tangent at $g_0=\frac{57}{100}$. **Exact** values:
$$Z_5\Bigl(\frac{57}{100}\Bigr)=\frac{9\,168\,880\,293}{10^{10}},\qquad
Z_5'\Bigl(\frac{57}{100}\Bigr)=2+\frac43g_0-\frac{43}{12}g_0^2-6g_0^3-5g_0^4
=-\frac{863\,661}{2\cdot10^7}\ (<0),$$
hence the tangent is decreasing and its maximum on $[\frac15,3^{-1/3}]$ is at $g=\frac15$:
$$Z_5(g)\ \le\ Z_5(g_0)+Z_5'(g_0)\Bigl(\frac15-g_0\Bigr)
=\frac{9\,168\,880\,293}{10^{10}}+\frac{863\,661}{2\cdot10^7}\cdot\frac{37}{100}
=\frac{9\,328\,657\,578}{10^{10}}\ <\ \frac{15}{16}=\frac{9\,375\,000\,000}{10^{10}} .$$
(inequality between integers; margin $46\,342\,422/10^{10}=0{,}0046$).

**(c) Conclusion.** With $a_{\min}\ge1$ (Lemma $a_{\min}$):
$\Xi\le\frac38\cdot\frac{15}{16}+\frac38=\frac{45+48}{128}=\frac{93}{128}<\frac{96}{128}=\frac34$.
$\square$

*(Checks: $\max Z=0{,}90986$ at $g=0{,}560$ ; $\max\Xi_{\text{exact}}=0{,}52127$ at
$g=0{,}354$ ; the actual margin of V3 is thus $30\%$, that of the written proof $3{,}1\%$.)*

---

### 4. All constants, bounded by rationals

No decimal in this document is "read from a table": here are the bounds, all
proved by inequalities between integers or by series with positive terms of ratio $\le\frac12$.

#### 4.1 Radicals

Each line is verified by raising to the indicated integer power (comparison of integers):

| constant | bound | verification |
|---|---|---|
| $\sqrt2$ | $1{,}41421<\sqrt2<1{,}41422$ | $141421^2<2\cdot10^{10}<141422^2$ |
| $\sqrt3$ | $\sqrt3<1{,}7320509$ | $17320509^2>3\cdot10^{14}$ |
| $\sqrt7$ | $\sqrt7<2{,}6457514$ | $26457514^2>7\cdot10^{14}$ |
| $2^{1/3}$ | $1{,}25992<2^{1/3}<1{,}25993$ | $125992^3<2\cdot10^{15}<125993^3$ |
| $2^{2/3}=4^{1/3}$ | $1{,}58740<2^{2/3}<1{,}58741$ | $158740^3<4\cdot10^{15}<158741^3$ |
| $2^{-2/3}$ | $2^{-2/3}<0{,}62997$, $>0{,}62996$ | $62997^3>\frac{10^{15}}4>62996^3$ |
| $2^{-5/3}$ | $2^{-5/3}<0{,}31499$ | $31499^3>\frac{10^{15}}{32}$ |
| $2^{-1/6}$ | $2^{-1/6}>0{,}89089$ | $89089^6<\frac{10^{30}}2$ |
| $3^{-1/3}$ | $3^{-1/3}<0{,}693362$ | $693362^3>\frac{10^{18}}3$ |
| $(3/4)^{2/3}$ | $(3/4)^{2/3}>0{,}82548$ | $82548^3<\frac9{16}10^{15}$ |

#### 4.2 $\pi$ and logarithms

$3{,}14159<\pi<3{,}14160$ (Archimedes, or any classical bound).
For logarithms we use $\operatorname{artanh}$, which gives **series with positive terms**
and hence an immediate bound (partial sum $\le$ value $\le$ partial sum $+$ geometric tail):
$$\ln2=2\operatorname{artanh}\tfrac13=2\sum_{k\ge0}\frac{3^{-(2k+1)}}{2k+1},\qquad
\ln3=2\operatorname{artanh}\tfrac12=2\sum_{k\ge0}\frac{2^{-(2k+1)}}{2k+1},$$
hence $0{,}693147<\ln2<0{,}693148$ and $1{,}098612<\ln3<1{,}098613$. Consequently
$$\ln\frac{256}9=8\ln2-2\ln3\ <\ 8(0{,}693148)-2(1{,}098612)=3{,}34796 .$$
For $W_1$ : $r:=\frac{\sqrt3+\sqrt7}2<2{,}18890115$, and with $x:=\frac r2-1<0{,}09445058$,
$\ln(1+x)\le x-\frac{x^2}2+\frac{x^3}3$ (alternating series, remainder $\le0$):
$$x-\frac{x^2}2+\frac{x^3}3<0{,}0902711,\qquad
W_1=\ln r+\frac\pi3<0{,}693148+0{,}0902711+\frac{3{,}14160}3<1{,}8306191 .$$

#### 4.3 The only transcendental constant of the chain: $B:=B\bigl(\frac12,\frac23\bigr)$

> **Lemma $\beta$ (reduction).** All Beta constants of the chain are expressed
> **rationally** in terms of $B$ and $\pi$:

$$B\bigl(\tfrac16,\tfrac12\bigr)=\frac{6\pi}B,\qquad
m_0=\tfrac12B\bigl(\tfrac12,\tfrac16\bigr)=\frac{3\pi}B,\qquad
B\bigl(\tfrac32,\tfrac23\bigr)=\frac37B,\qquad
B\bigl(\tfrac52,\tfrac23\bigr)=\frac{27}{91}B,$$
and $L_0=2^{1/3}B\bigl(\frac16,\frac12\bigr)=\dfrac{6\cdot2^{1/3}\pi}B$.
$$

*Proof.* $B(\frac16,\frac12)B(\frac12,\frac23) =\frac{\Gamma(\frac16)\Gamma(\frac12)}{\Gamma(\frac23)}\cdot \frac{\Gamma(\frac12)\Gamma(\frac23)}{\Gamma(\frac76)} =\frac{\Gamma(\frac16)\pi}{\Gamma(\frac76)}=6\pi$, because $\Gamma(\frac76)=\frac16\Gamma(\frac16)$ and
$\Gamma(\frac12)^2=\pi$. Next
$B(\frac32,\frac23)=\frac{\Gamma(\frac32)\Gamma(\frac23)}{\Gamma(\frac{13}6)}$ with
$\Gamma(\frac32)=\frac12\Gamma(\frac12)$ and $\Gamma(\frac{13}6)=\frac76\Gamma(\frac76)$, hence
the factor $\frac{1/2}{7/6}=\frac37$ ; similarly
$\Gamma(\frac52)=\frac34\Gamma(\frac12)$, $\Gamma(\frac{19}6)=\frac{13}6\cdot\frac76\Gamma(\frac76)$
give $\frac{3/4}{(13/6)(7/6)}=\frac34\cdot\frac{36}{91}=\frac{27}{91}$. Finally
$m_0=\frac12B(\frac16,\frac12)$. $\square$

> **Lemma B (rational bound for $B$).**

$$B=2^{2/3}\sum_{k\ge0}\frac{c_k}{2^k\bigl(k+\frac23\bigr)},\qquad
c_0=1,\quad c_k=c_{k-1}\frac{k-\frac23}k\ (>0),$$
and, truncating at $k=8$:
$$\boxed{\ 2{,}5870\ <\ B\ <\ 2{,}5872\ }$$
(more precisely $2{,}58706<B<2{,}58714$).

*Proof.* $B=\int_0^1t^{-1/2}(1-t)^{-1/3}dt$ ; with $t=u^2$, $B=2\int_0^1(1-u^2)^{-1/3}du$ ; with $s=1-u$, $$B=2\int_0^1s^{-1/3}(2-s)^{-1/3}ds=2^{2/3}\int_0^1s^{-1/3}\Bigl(1-\frac s2\Bigr)^{-1/3}ds .$$ The binomial series $\bigl(1-\frac s2\bigr)^{-1/3}=\sum_kc_k\bigl(\frac s2\bigr)^k$ has **all its coefficients positive** and converges uniformly on $[0,1]$ (ratio $\le\frac12$) ; termwise integration ($\int_0^1s^{k-1/3}ds=\frac1{k+2/3}$) gives the formula. The first nine terms $T_k=\frac{c_k}{2^k(k+2/3)}$ are **exactly** $$\frac32,\ \frac1{10},\ \frac1{48},\ \frac7{1188},\ \frac5{2592},\ \frac{91}{132192},\ \frac{91}{349920},\ \frac{247}{2414448},\ \frac{209}{5038848},$$ with sum $S_8=\dfrac{176\,600\,061\,401}{108\,360\,426\,240}=1{,}6297468322\ldots$ For the tail: $c_k$ decreases ($\frac{c_k}{c_{k-1}}=1-\frac2{3k}<1$) and $c_9=\frac{135850}{1594323}<\frac{11}{128}$, $k+\frac23\ge\frac{29}3$, hence $$0<\sum_{k\ge9}T_k\le\frac{11}{128}\cdot\frac3{29}\sum_{k\ge9}2^{-k} =\frac{11}{128}\cdot\frac3{29}\cdot\frac1{256}=\frac{33}{950272}<3{,}473\cdot10^{-5}.$$ With $1{,}58740<2^{2/3}<1{,}58741$ (§4.1): $$B>1{,}58740\cdot S_8>2{,}58706,\qquad B<1{,}58741\Bigl(S_8+\frac{33}{950272}\Bigr)<2{,}58714 . \qquad\square$$

Hence, by Lemma $\beta$ and $3{,}14159<\pi<3{,}14160$: $$m_0=\frac{3\pi}B<\frac{3\cdot3{,}14160}{2{,}58706}<3{,}64306,\qquad B\bigl(\tfrac16,\tfrac12\bigr)=\frac{6\pi}B>\frac{6\cdot3{,}14159}{2{,}58714}>7{,}28582,$$ $$B\bigl(\tfrac32,\tfrac23\bigr)=\tfrac37B<1{,}10878,\qquad B\bigl(\tfrac52,\tfrac23\bigr)=\tfrac{27}{91}B<0{,}76762,\qquad L_0=\frac{6\cdot2^{1/3}\pi}B>9{,}17963 .$$ *(True values: $2{,}5871096$; $3{,}6429760$; $7{,}2859519$; $1{,}1087612$; $0{,}7676039$; $9{,}1797242$ — all bounds are on the correct side.)*

#### 4.4 The constant $\kappa_N$

$$\kappa_N=\int_{1/2}^1\!\!|N|\,d\upsilon =\int_0^{1/2}\frac{dt}{t^{1/3}\sqrt{1-t}}-6\bigl(1-2^{-1/6}\bigr).$$ By convexity of $t\mapsto(1-t)^{-1/2}$, the chord majorizes on $[0,\frac12]$: $(1-t)^{-1/2}\le1+2(\sqrt2-1)t$, hence $$\kappa_N\le\frac32\cdot2^{-2/3}+\frac65(\sqrt2-1)2^{-5/3}-6\bigl(1-2^{-1/6}\bigr) <\frac32(0{,}62997)+\frac65(0{,}41422)(0{,}31499)-6(1-0{,}89089)=0{,}44687<0{,}4469 .$$ *(True value of the upper bound: $0{,}4468960$; true value of $\kappa_N$: $0{,}4330$.)*

#### 4.5 The uniform bound $\mathcal I/\kappa$, with rational constants only

The quadratures of Theorem W and Theorem $\Lambda$ (Part VI) give $$U_A=2\Bigl(\sqrt3\,W_1+\tfrac12W_2-3\cdot4^{-1/3}W_3\Bigr),\qquad W_1=\ln\frac{\sqrt3+\sqrt7}2+\frac\pi3,\quad W_2=\frac{\sqrt7-1}2,$$ $$W_3\ \ge\ \Bigl(\tfrac34\Bigr)^{2/3}\sum_{k=0}^4\binom{4k}{2k}\frac{(9/16)^k}{16^k\,(2k+\frac23)} \ >\ 1{,}325664,\qquad U_B=\frac{3+7\cdot3^{-1/3}}{16}\ln\frac{256}9 .$$ Using only the bounds from §4.1–4.2 (upper bounds for $W_1,W_2,\ln\frac{256}9,3^{-1/3}$; lower bounds for $W_3$ and $4^{-1/3}$): $$U_A<2{,}15364,\qquad U_B<1{,}64334,\qquad \boxed{\ \frac{\mathcal I}\kappa\ \le\ U_A+U_B\ <\ 3{,}79697\ <\ 3{,}80\ }$$ — the bound $U=3{,}80$ of the chain is thus obtained **without any numerical evaluation**.

#### 4.6 A posteriori check of $\mathcal I/\kappa$ on a grid (not a proof)

The bound $U$ is uniform by the analytic arguments of Lemma W / Theorems $\Lambda$, U.
The following table records floating-point values of the **exact** integrand
$\mathcal I/\kappa$ for information only; it does **not** replace the analytic bound
$U<3{,}80$:

| $\varepsilon$ | $10^{-8}$ | $10^{-4}$ | $10^{-2}$ | $0{,}05$ | $0{,}1$ | $0{,}2$ | $0{,}3$ | $0{,}4$ | $0{,}5$ |
|---|---|---|---|---|---|---|---|---|---|
| $\mathcal I/\kappa$ | $3{,}37676$ | $3{,}37708$ | $3{,}38922$ | $3{,}41810$ | $3{,}44347$ | $3{,}47867$ | $3{,}50088$ | $3{,}51337$ | $3{,}51742$ |

On this sample the values stay below $3{,}52$, hence below the proved $U=3{,}797$.

#### 4.7 $(\star)$ with rational constants only

Replacing everywhere $B,\pi,2^{1/3},m_0,\kappa_N$ by the bounds above **in the unfavorable direction** (lower bound of $B$ and upper bound of $m_0$ in the V1 route; upper bound of $B$ and lower bound of $\frac{6\pi}B$ in the chord route) yields the thresholds below. The comparison $U/$threshold is an **analytic** comparison of the uniform majorant $U=3{,}80$ to the **rational lower bounds** of the right-hand side of $(\star)$ (not a floating-point sweep of the true $\mathcal I$):

Same partition as Part VI §6: V1 on $(0,\frac15]$, chord on $(\frac15,\frac12]$.
One retained row per $\varepsilon$ (no duplicate $\varepsilon=\frac15$ with two routes).

| $\varepsilon$ | retained route | threshold$(\star)$ | $U/$threshold | margin |
|---|---|---|---|---|
| $10^{-6}$ | V1 | $4{,}88922$ | $0{,}7772$ | $22{,}3\%$ |
| $0{,}05$ | V1 | $4{,}74164$ | $0{,}8014$ | $19{,}9\%$ |
| $0{,}10$ | V1 | $4{,}61683$ | $0{,}8231$ | $17{,}7\%$ |
| $0{,}15$ | V1 | $4{,}49006$ | $0{,}8463$ | $15{,}4\%$ |
| $\frac15$ | V1 | $4{,}35592$ | $0{,}8724$ | $12{,}8\%$ |
| $0{,}25$ | chord | $4{,}45856$ | $0{,}8523$ | $14{,}8\%$ |
| $0{,}30$ | chord | $4{,}55235$ | $0{,}8347$ | $16{,}5\%$ |
| $0{,}40$ | chord | $4{,}63952$ | $0{,}8191$ | $18{,}1\%$ |
| $0{,}50$ | chord | $4{,}66151$ | $0{,}8152$ | $18{,}5\%$ |

Constraining retained sample: $\varepsilon=\frac15$, margin **$12{,}8\%$** vs $U=3{,}80$.
(Optional overlap: chord at $\varepsilon=\frac15$ gives threshold $\approx4{,}2933$, margin
$\approx11{,}5\%$ — a different formula; both beat $U$.) Floating-point sweeps, when
present, are **a posteriori only**.

---

### 5. Summary of the retained claim

| Element | Status |
|---|---|
| Domain reduction (critiques on $E$, $b\le0$) | **cited** (Eremenko–Hayman; Tao Prop. 1.2) — not reproven here |
| $\|\Pi\|=4\|x-\varepsilon\|$, $\kappa^2=\varepsilon(1-\varepsilon)$ | proved (Lemma 0) |
| Theorems C, D, E, Lemma E, Theorem M | proved in Parts III–IV as written |
| Lemma P (rational parametrization) | **proved** (§1) |
| **V2** ($\Sigma\le2\sqrt{3g}+\frac1{2g}$, $g\ge3^{-1/3}$) | **proved** (§2; extends to $g\ge2^{-4/3}$) |
| Lemma $a_{\min}$, $a_{\min}\ge1$ | **proved** (§3.1) |
| Lemma R (rational upper bound) | **proved** (§3.3) |
| **V3** ($\Sigma-3\le\frac34g^2+\frac74g^3$, $g\le3^{-1/3}$) | **proved** (§3.4; $\Xi\le\frac{93}{128}<\frac34$) |
| Theorems Z, W, $\Lambda$, U ($\mathcal I/\kappa\le3{,}797$) | proved (Part VI) |
| Theorem $\Lambda_{\mathrm{corde}}$ | proved (same §4) |
| V1 ($E\le\frac{181}{100}\varepsilon^{5/6}$ on $(0,\frac15]$) | proved (Part V §1 + VII §4) |
| Constants ($B$, $\pi$, logs, radicals, $\kappa_N$) | **bounded by rationals** (§4) |
| Python / grid diagnostics | **a posteriori only** |

> **Theorem (EHP $d=3$, critical-on-$E$ family — retained conclusion).**
> For every $\varepsilon\in(0,\frac12]$ (i.e. every $\kappa\in(0,\frac12]$,
> $\kappa^2=\varepsilon(1-\varepsilon)$), V2 and V3 validate the radial upper bound $\Phi$ of
> Theorem Z; Theorems W, $\Lambda$, U yield $\mathcal I/\kappa\le3{,}797$; V1 and
> Theorem $\Lambda_{\mathrm{corde}}$ give the threshold of $(\star)$. Hence
>
> $$\frac{\mathcal I}\kappa\ \le\ 3{,}797\ <\ \frac32\frac{\Delta_G}{\kappa^{1/3}}
> \ \Longrightarrow\ D<\Delta_G\ \Longrightarrow\ L(\kappa)<L_0,$$
>
> with equality only at $\kappa=0$ ($p_0(z)=z^3-1$); and by Theorem F (Part III,
> collapse of branches), $\ell(E(p))<L_0$ for every critical-on-$E$ family branch.
> Combined with the **cited** domain reduction (Part I), this yields the conditional
> Main theorem of Part 0.

**Scope caveat.** The retained ingredients are Cardano, Cauchy–Schwarz, Taylor–Lagrange,
convexity/concavity of explicit polynomials, series with positive terms of ratio
$\le\frac12$, and finitely many integer inequalities (including $69696>68694$ for V2 and
$9\,328\,657\,578<9\,375\,000\,000$ for V3). The document does **not** claim an
unconditional proof from first principles of the domain reduction.

*A posteriori checks (outside logical chain): scripts in `proof/python/`.*

*Lean formalization / machine check: see Appendix B.*

---

# Appendix A — Supporting Python scripts

These scripts are **not** part of the logical proof. They only re-check printed decimals,
algebraic identities, and numerical margins after the analytic arguments are complete.
All five files sit in the subdirectory `proof/python/` next to this document
(`maths/leminiscates/proof/python/`).

| Script | Brief description |
|--------|-------------------|
| `check_constantes.py` | A posteriori checks of rational bounds for $B=B(\frac12,\frac23)$ and related constants; verifies that routes $(\star)$ still hold when transcendentals are replaced by those bounds; spot-checks V2/V3 inequalities. |
| `check_quadratures.py` | Numerical audit of the quadrature constants from Theorems Z, W, $\Lambda$, U (e.g. $U_A$, $U_B$, $\mathcal I/\kappa$); measures the gap between the analytic majorant and the exact radial integral. |
| `check_V123.py` | Symbolic/numeric checks for V1–V3 identities (e.g. $\|\Pi\|=4\|x-\varepsilon\|$, Lemma $\psi$ factorisation, Cardano/Taylor expansions); validates explicit constants used in the write-up. |
| `lemniscates_d3_kappa_Qsup.py` | Checks branch collapse ($A\mapsto A\omega$ is a rotation of the lemniscate) and the uniform target bound for $Q(\kappa)$ against $\Delta_G$. |
| `lemniscates_d3_kappa_master_check.py` | Master verification of the $\kappa$-parametrisation of the critical-on-$E$ family: cubic for $u_k$, formula for $\|\Pi\|$, Cardano form of $\Sigma$, splitting $L=G+D$, and the budget $D<\Delta_G$. |

**Dependencies.** `numpy`, `scipy`, `mpmath`, and (for `check_V123.py`) `sympy`.

**How to run** (from the `proof/python/` subdirectory):

```bash
cd maths/leminiscates/proof/python
python check_constantes.py
python check_quadratures.py
python check_V123.py
python lemniscates_d3_kappa_Qsup.py
python lemniscates_d3_kappa_master_check.py
```

---

# Appendix B — Lean 4 verification (commands and restrictions)

This appendix records how to **machine-check** the Lean formalization of the $d=3$ chain, and what a successful check **does and does not** mean. The Lean project lives at

`maths/leminiscates/proof/lean_ehp_d3/`

(companion modules under `LeanEhpD3/`, interface `LeanEhpD3/Conjecture.lean`).

## B.1 Commands (local verification)

From a shell with [elan](https://github.com/leanprover/elan) installed:

```bash
cd maths/leminiscates/proof/lean_ehp_d3
export PATH="$HOME/.elan/bin:$PATH"

# 1) Type-check the library (required)
lake build LeanEhpD3

# 2) Ensure there is no intentional hole (required)
#    Note: `\bsorry\b` also matches inside "sorry-free"; use a tighter pattern:
grep -RInE '(^|[^[:alnum:]_-])(sorry|admit)([^[:alnum:]_-]|$)' --include='*.lean' --exclude-dir=.lake .

# 3) Optional bundled checklist (build + sorry scan + Conjecture.olean;
#    the lite native exe is best-effort and may SKIP on linker issues)
bash scripts/verify_ehp_d3_lean.sh
```

**Success criteria for a machine check of the formalized chain:**

| Check | Expected result |
|-------|-----------------|
| `lake build LeanEhpD3` | ends with `Build completed successfully` |
| `sorry` / `admit` scan | **no** matches in project sources (outside `.lake/`) |
| `LeanEhpD3/Conjecture.olean` | present under `.lake/build/lib/` after a green build |

Warnings of the form `unused variable`, `Try this: ring_nf`, or `batteries: repository has local changes` are **not** failures. Only `error:` / `Build failed` abort verification.

**Artefacts to keep** if you need to document a check: the console log of `lake build LeanEhpD3`, and the git commit (or archive) of the `.lean` sources used for that build.

## B.2 Restrictions — what Lean verifies

A green build + zero `sorry` means: Lean’s kernel has accepted every proof in the compiled modules. It does **not** by itself mean “EHP for all monic cubics is proved with no external hypothesis.”

Reading `LeanEhpD3/Conjecture.lean`:

| Statement (Lean name) | Status |
|-----------------------|--------|
| Family / Route-1 (`ehp_d3_family_*`, `master_gap`, $\Delta'$, zones, Th. U, …) | **proved in Lean** on $\varepsilon\in(0,1/5]$ only |
| Route 2 / chord bound on $\varepsilon\in(\frac15,\frac12]$ | **fragment** without Lean holes (`DeltaRoute2`/`Chord`/`Lambda`/`Gap`): algebraic chord core; chord lemma; `Λ`/`Λ♯` + Beta recurrence `Beta32`/`Beta52`; change-of-variables; uniform `gap≥41/25⇒19/5<thr₂`; unconditional `gapFlat B16 (1/5)≥41/25`. Remaining: integrability for unconditional `Λ≤Λ♯`, widen `DomainReductionD3.window`, wire into `ehp_d3` |
| Full `ehp_d3` for every monic cubic | **conditional** on `DomainReductionD3` (cited Part I); the Lean axiom also forces the reduction into the Route-1 window (`ε ≤ 1/5`) |

**Correct claim after a green check:**

> Lean verifies the Route-1 / family formalization (`lake build` green, no `sorry`). It does **not** certify Route 2, nor an unconditional EHP for all monic cubics.

**Incorrect claims:**

> “`lake build` ⇒ EHP fully proved”; or “Lean checks $(\star)$ on all $(0,\frac12]$.”

## B.3 Relation to this analytic document

- This markdown file is the **analytic** companion; Appendix A (Python scripts in `proof/python/`) remains **outside** the logical chain.
- The Lean project formalizes (and machine-checks) the retained algebraic/analytic pieces of that chain, with Part I kept as a **named** hypothesis exactly as in the prose (“domain reduction cited”).
- A `LEAN_VALIDATED` line in an AI dialogue log is **not** a certificate; only a local green `lake build` + `sorry`-free sources is.

---

# Appendix C — Public repository

The materials of this directory (analytic write-up, Python scripts, Lean project)
are published at:

**https://github.com/bertrandchatelet-rgb/ia/tree/main/EhpD3**

See also the repository [README.md](https://github.com/bertrandchatelet-rgb/ia/blob/main/EhpD3/README.md) in this folder.

---

# End of document

*Chain retained: cited reduction (I) → $L_0$ (II) → $G+D$ (III) → $(\star)$ (IV) → V1 (V) → quadratures (VI) → V2/V3/constants (VII).*
*Author: Bertrand Chatelet.*
---

# Mise a jour — 2026-08-24 : validation Lean complete (session converse-lean agentique)

Resultat de la session de dialogue automatique (proposeur : agent OpenCode `deepseek-v4-flash` avec edition reelle des fichiers + `lake build` ; verificateur : `deepseek-v4-flash`), arretee le 24/08 et verifiee manuellement :

- **`lake build EHP3` : VERT** (verifie le 24/08 — `Build completed successfully.` ; seuls des warnings cosmétiques de linter `unnecessarySimpa` / suggestions `ring_nf`).
- **Zero `sorry` / `admit`** dans les sources des deux projets (scan `grep` sur `lean_ehp_d3` + `EHP3`).
- **`LEAN_VALIDATED`** declare par le verificateur au tour 50 (log : `maths/logs-lean.md` du workspace).
- Theoreme final `EHP3.ehp_degree_three` prouve sans axiome non cite ; seule hypothese restante, explicitement nommee : `DomainReductionD3` (EH/Tao Part I), conforme au brief.

## Modules Lean ajoutes / renforces dans `lean_ehp_d3` (bibliotheque)

- Nouveaux : `LeanEhpD3/DeltaRoute2Mono.lean`, `LeanEhpD3/DeltaRoute2Close.lean`, `LeanEhpD3/DeltaRoute2Wire.lean` (fermeture Route 2, desormais importes par `LeanEhpD3.lean`).
- Modifies : `LeanEhpD3.lean`, `LeanEhpD3/Conjecture.lean`, `LeanEhpD3/Basic.lean`, `LeanEhpD3/CoareaChart.lean`, `LeanEhpD3/CoareaChart2.lean`, `LeanEhpD3/CoareaClose.lean`, `LeanEhpD3/CoareaGof.lean`, `LeanEhpD3/CoareaIdent.lean`, `LeanEhpD3/CoareaJacSub.lean`, `LeanEhpD3/DeltaRoute2.lean`, `LeanEhpD3/DeltaRoute2Gap.lean`.

## Notes

- Les fichiers `Scratch.lean`, `Test.lean`, `Tmp2/3/4.lean` crees pendant la session sont des artefacts de travail (non importes par le build) : **ne pas committer**.
- `lean/EHP3/axioms_check.lean` (projet chapeau) verifie l'absence d'axiomes non cites : a conserver/committer avec le projet EHP3 si celui-ci est versionne.
