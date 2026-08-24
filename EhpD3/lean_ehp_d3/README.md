# Lean formalization — EHP lemniscate conjecture, degree 3

Companion to [`../proof_d3_en.md`](../proof_d3_en.md).

## Analytical status (audit of `proof_d3_en.md`)

**Claim proved analytically in the document (conditional):**
for the **critical-on-$E$ family** $p(z)=z^3+Az+b$ ($b\le0$, critical points on $E$),
one has $\ell(E(p))<L_0=\ell(E(z^3-1))$ except at $p\equiv z^3-1$ (up to rotation).

**Chain:** $L=G+D$ → master inequality $(\star)$ → V1 / chord + V2 + V3 →
Theorems Z, W, $\Lambda$, U ($\mathcal I/\kappa\le 3.797$) → rational bounds on constants.

**Not re-proved here (cited):**
domain reduction (Eremenko–Hayman / Tao Prop. 1.2): maximizers are connected,
critical points on $E$, normalizable to the family above. Without this citation,
the document proves the **family** case, not EHP for *all* monic cubics.

**Outside the logical chain:** Python scripts in Appendix A (a posteriori checks only).
Lemma E' in an early Part III draft is marked numerical; the retained closure uses
the proved minorant of $\Delta_G$ from Parts IV–VII instead.

## Formalization plan

| Phase | Content | Status |
|-------|---------|--------|
| 0 | Integer certificates (V2/V3) | **done** |
| 1 | Lemma R; $\kappa^2=\varepsilon(1-\varepsilon)$ | **done** |
| 2 | AM–GM $\Sigma\ge3$ | **done** (`Cardano.lean`) |
| 3 | Lemma P algebraic core ($n-m=1/s$, $g=(s^3-1)/(3s^2)$) | **done** (`LemmaP.lean`) |
| 4 | V2 skeleton + certificate link | **done** (`V2.lean`) |
| 5 | Trig moments $m_j$; Lemma E; Theorem D | **done** (`theorem_D`) |
| 6 | Positivity of $\mathcal C(w)$ on $[0,1/4]$ | **done** (`Cw.lean`) |
| 6b | Lemma W: $F\leftrightarrow\mathcal C$ | **done** (`LemmaW.lean`) |
| 6c | Domain $s\ge4^{1/3}\Rightarrow w\le1/4$, $F>0$ | **done** |
| 6d | Bounds $\underline a,\bar a$, mono, $\Sigma\le\mathcal S^\sharp$ | **done** (`Bounds.lean`) |
| 6e | Cardano radius: $p_3\ge1/2$, Lemma R réel, $\underline a\le a\le\bar a$ | **done** (`CardanoBounds.lean`) |
| 6f | V3: $Z\le15/16$, $\Xi\le(3/8)Z+(3/8)a_{\min}^{-5/2}$, $\Xi<3/4$ | **done** (`V3.lean`, `prop_V3`) |
| 6g | Constantes radicaux; `a_min` (AM–GM + `ell≥1`) | **done** |
| 6h | Lemma ψ (V1) : `psiPoly`, forme `t`, `ψ(υ)≤(1/3)(υ-1)^{-5/6}` | **done** |
| 6i | V1 : identité `k`, Φ-split, domaine `(0,1/5]` | **done** (`V1.lean`) |
| 6j | Thm Z : `P±`, poids, `Φ>0` sur `(0,3/4]` | **done** |
| 6k | WeightMono : critère `∂_β ŵ`, `P±>0`, ratio | **done** |
| 6l | Thm Λ : Lemma S (`S₊²S₋²≤16`), coeff Λ₂ | **done** |
| 6m | Thm U : `UA+UB < 19/5` | **done** |
| 6n | PropV1 packaging + Master `(★)` | **done** |
| 7a | Quadratures `W₁`, `W₂` : formes closes exactes (TFC) | **done** (`Quadratures.lean`) |
| 7b | Minorant ponctuel `ŵ₁ ≥ 1+(3/8)z²+(35/128)z⁴+…` (`k≤4`) ; `W₃ ≥ 13256/10000` | **done** (`Quadratures.lean`) |
| 7c | `U_A` dérivé des quadratures : `U_A ≤ 2155/1000` | **done** (`TheoremW.lean`) |
| 7d | `U_B(Λ) ≤ 1.6434` si `Λ ≤ log(256/9)` ; `U_A+U_B < 19/5` | **done** (conditionnel à `Λ_log`) |
| 7e | Forme close `Λ_log = log(16 S₊²S₋²/9)` (intégrale impropre) | **ouvert** |
| 7f | Minorant `ŵ₁` à l'ordre `k ≤ 4` (pour atteindre `19/5`) | **done** |
| 7g | Réduction Théorème Z : `ℐ/κ = Σ_σ ∫ Φ/√P_σ` | **ouvert** |
| 7h | Lemme W analytique (`∂_β ŵ > 0` ⇒ `ŵ ≤ ŵ₁`) | **ouvert** (critère algébrique fait) |
| 7i | Minorant `Δ_G` / `Υ_{1/3}` (Beta, cordes) | **partiel** (corde + `Λ≤Λ♯` conditionnel + `gapFlat(B16,1/5)≥41/25`; reste: intégrabilité, fenêtre, `ehp_d3`) |
| 7j | Pont géométrique `ℓ(E(p)) ↔ L = G + D` | **ouvert** |
| 8 | Domain reduction (Eremenko–Hayman / Tao) | **cité** |

### Modules

| File | Proved content |
|------|----------------|
| `IntegerBounds.lean` | $69696>68694$, $9328657578<9375000000$ |
| `LemmaR.lean` | cleared polynomial identity |
| `KappaEps.lean` | $\kappa^2=\varepsilon(1-\varepsilon)$ (algebraic) |
| `AMGM.lean` / `Cardano.lean` | $xyz=1\Rightarrow x+y+z\ge3$ |
| `LemmaP.lean` | parametrization identities for $m,n,s,g$ |
| `V2.lean` | V2 certificate + `g_of_s` link |
| `Moments.lean` | $\sum m_j=0$, $\sum m_j^2=3/2$, $\sum m_j^3=(3/4)\cos3\psi$ |
| `LemmaE.lean` | $\sqrt{1+s}\le1+s/2-s^2/8+s^3/16$ ($s\ge-1$) |
| `TheoremD.lean` | $\Sigma\le3\sqrt a-\frac{3g^2}{4a^{3/2}}+\frac{3g^3\cos3\psi}{8a^{5/2}}$ |
| `Cw.lean` | $\mathcal C(w)\ge q(\sqrt w)$, $q$ antitone, $\mathcal C>0$ on $[0,1/4]$ |
| `LemmaW.lean` | $(\sqrt g/(2\sqrt3))F=\mathcal C$; $s\ge4^{1/3}\Rightarrow F>0$ |
| `Bounds.lean` | $\xi+g^2/\xi$ mono/AM-GM; head mono; $\Sigma\le\mathcal S^\sharp$ |
| `CardanoBounds.lean` | $p_3\ge1/2$; $|P|^2\ge2^{-2/3}$; Lemma R; `RadiusHyp` |
| `V3.lean` | $Z\le15/16$; Lemma R→$Z$; `prop_V3`: $\Xi<3/4$ si $a_{\min}\ge1$ |
| `Constants.lean` | $3^{-1/3}<3/4$; $(4/3)g^3\le g^2$ sur $(0,3/4]$ |
| `AMin.lean` | $a_{\min}=2g>1$ (AM–GM); `ell\ge1` si $\sigma\le1/4$; `prop_V3_of_ell` |
| `LemmaPsi.lean` | Lemma $\psi$ complet : `psiPoly\le0`, `3(\sqrt t-t^{5/6})\le1-t`, $\psi(\upsilon)\le\frac13(\upsilon-1)^{-5/6}$ |
| `V1.lean` | identité $(1-s)^{-1/2}-1=s\,k(s)$; Φ-split; domaines V1 |
| `TheoremZ.lean` | `P±` factorisés; poids; `Φ_A`/`Φ_B`; **`Φ>0` sur `(0,3/4]`** |
| `WeightMono.lean` | Lemma W algébrique : `P±>0`, `(1-r)/(1+r)=βz/(1-B)`, critère mono |
| `TheoremLambda.lean` | Lemma S : produit ≤16 ; borne coeff Λ₂ ; `UA+UB<19/5` |
| `TheoremU.lean` | `U=19/5`, `UA+UB<U` |
| `PropV1.lean` | constantes rationnelles V1 (`m₀`, `κ_N`, `181/100`) |
| `Quadratures.lean` | **$W_1=\ln\frac{\sqrt3+\sqrt7}2+\frac\pi3$, $W_2=\frac{\sqrt7-1}2$ (exacts, TFC)** ; $\hat w_1$ octique $k\le4$ ; $W_3\ge 1{,}3256$ |
| `TheoremW.lean` | $U_A$ **défini par les quadratures** ; $U_A\le 2{,}155$ ; $\log3\ge1{,}0986$ ; $\log\frac{256}9\le3{,}348$ ; $U_A+U_B(\Lambda)<19/5$ |
| `Master.lean` | squelette `(★)` : `I≤U<Δ ⇒ I<Δ` ; ré-exports certifiés |
| `Conjecture.lean` | interface conditionnelle (réduction citée + `StarBoundsD3`) |
| `Audit.lean` | `#guard_msgs` sur `#print axioms` : aucun `sorryAx`, aucun `ofReduceBool` |

## Ce qui est prouvé / manquant / cité

**(i) Prouvé en Lean (build vert, axiomes standard uniquement)** — tous les lemmes
algébriques des phases 0–6, plus les quadratures $W_1$, $W_2$ exactes, le minorant
octique $k\le4$ de $W_3$ ($W_3\ge1{,}3256$), $U_A\le2{,}155$, et
$U_A+U_B(\Lambda)<19/5$ dès que $0\le\Lambda\le\log(256/9)$.

**(ii) Théorèmes encore manquants** — les maillons *analytiques* de la chaîne :
la réduction du Théorème Z (l'identité $\mathcal I/\kappa=\sum_\sigma\int_0^{z_\sigma}\Phi/\sqrt{P_\sigma}$),
le Lemme W sous forme analytique (monotonie de $\hat w$ en $\beta_0$ — seul le critère
algébrique $\frac{1-\rho}{1+\rho}\ge\frac{\beta z}{2}$ est prouvé), la forme close
$\Lambda_{\log}$, le minorant de $\Delta_G$, et le pont géométrique
$\ell(E(p))\leftrightarrow L=G+D$. Tant que ceux-ci manquent,
`TheoremU.UA`/`TheoremU.UB` restent des **décimales du papier** et
`Conjecture.StarBoundsD3` porte `I ≤ U` et `U < Δ` en **champs de structure** :
`ehp_d3_of_reduction_and_star` est donc un schéma logique, pas une preuve d'EHP.

**(iii) Cité (non re-prouvé)** — la réduction de domaine Eremenko–Hayman /
Tao Prop. 1.2, portée par `Conjecture.DomainReductionD3`.

## Build

Mathlib is required via a **local clone** (the shared `/mnt/g` drive breaks large `git checkout`s):

```bash
export PATH="$HOME/.elan/bin:$PATH"
cd /mnt/g/ngs/scripts/maths/leminiscates/proof/lean_ehp_d3
lake build LeanEhpD3
```

Mathlib lives at `/home/vagrant/lean_deps/mathlib4` (see `lakefile.toml`).
Cache `.olean` files were fetched with `lake exe cache get` during setup.
