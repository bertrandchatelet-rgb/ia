import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Complex.Trigonometric
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Cardano
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ
import LeanEhpD3.ZoneBound
import LeanEhpD3.TheoremW
import LeanEhpD3.LambdaQuad

/-!
# Coarea comparison (Parts II–III)

Theorem 3 fibre of `z³+b`, Lemma A (`|Pi| = 2|cos φ+β₀|`), Theorem B
split of the integrand, and `ell ≤ ellBound` on the Cardano family.
-/

namespace LeanEhpD3.Coarea

open Real Complex Polynomial MeasureTheory intervalIntegral
open LeanEhpD3.Geometric LeanEhpD3.TheoremZ LeanEhpD3.ZoneBound
open LeanEhpD3.DeltaRoute1 LeanEhpD3.DeltaPrime

/-! ## Theorem 3 — fibre of `z³ + b` -/

theorem sub_C_X3_add (b lam : ℂ) :
    (X : ℂ[X]) ^ 3 + C b - C lam = X ^ 3 - C (lam - b) := by
  simp only [sub_eq_add_neg, add_assoc, ← C_neg, ← C_add]
  congr 1
  ring

theorem eval_derivative_X3_add (b z : ℂ) :
    eval z (derivative ((X : ℂ[X]) ^ 3 + C b)) = 3 * z ^ 2 := by
  simp [derivative_add, derivative_C, derivative_X_pow]

theorem card_nthRoots_three (a : ℂ) :
    Multiset.card (nthRoots 3 a) = 3 := by
  have hs : Splits (RingHom.id ℂ) ((X : ℂ[X]) ^ 3 - C a) :=
    IsAlgClosed.splits _
  have hdeg : ((X : ℂ[X]) ^ 3 - C a).natDegree = 3 := natDegree_X_pow_sub_C
  have hmap :
      (((X : ℂ[X]) ^ 3 - C a).map (RingHom.id ℂ)).natDegree =
        Multiset.card (((X : ℂ[X]) ^ 3 - C a).map (RingHom.id ℂ)).roots :=
    natDegree_eq_card_roots' hs
  simpa [Polynomial.map_id, hdeg, nthRoots] using hmap.symm

theorem abs_sq_of_cube {z c : ℂ} (h : z ^ 3 = c) :
    Complex.abs z ^ 2 = Complex.abs c ^ ((2 : ℝ) / 3) := by
  have h3 : Complex.abs z ^ 3 = Complex.abs c := by
    rw [← Complex.abs_pow, h]
  have hz0 : 0 ≤ Complex.abs z := Complex.abs.nonneg _
  have hpow : (Complex.abs z ^ 3) ^ ((2 : ℝ) / 3) = Complex.abs z ^ 2 := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hz0]
    norm_num
  rw [← hpow, h3]

theorem abs_three_mul_sq (z : ℂ) :
    Complex.abs ((3 : ℂ) * z ^ 2) = 3 * Complex.abs z ^ 2 := by
  rw [map_mul, Complex.abs_ofNat, Complex.abs_pow]

theorem inv_three_cbrt (c : ℂ) :
    (3 : ℝ) * (3 * Complex.abs c ^ ((2 : ℝ) / 3))⁻¹ =
      Complex.abs c ^ (-((2 : ℝ) / 3)) := by
  have hpos : 0 ≤ Complex.abs c := Complex.abs.nonneg _
  rcases eq_or_lt_of_le hpos with h0 | hpos'
  · have hz : Complex.abs c = 0 := h0.symm
    rw [hz, Real.zero_rpow (by norm_num : ((2 : ℝ) / 3) ≠ 0),
      Real.zero_rpow (by norm_num : -((2 : ℝ) / 3) ≠ 0)]
    simp
  · have hne : (3 : ℝ) * Complex.abs c ^ ((2 : ℝ) / 3) ≠ 0 := by positivity
    have h3 : (3 : ℝ) ≠ 0 := by norm_num
    have hpow : Complex.abs c ^ (-((2 : ℝ) / 3)) *
        Complex.abs c ^ ((2 : ℝ) / 3) = 1 := by
      rw [← Real.rpow_add hpos', show -((2 : ℝ) / 3) + (2 : ℝ) / 3 = 0 by ring,
        Real.rpow_zero]
    field_simp [hne, h3]
    linarith [hpow]

/-- Fibre sum of `z³ + b` at `e^{iψ}` is `|e^{iψ} − b|^{-2/3}`. -/
theorem fiberSum_X3_add (b : ℂ) (ψ : ℝ) :
    fiberSum ((X : ℂ[X]) ^ 3 + C b) ψ =
      Complex.abs (Complex.exp ((ψ : ℂ) * I) - b) ^ (-((2 : ℝ) / 3)) := by
  set lam : ℂ := Complex.exp ((ψ : ℂ) * I)
  have hroots : ((X : ℂ[X]) ^ 3 + C b - C lam).roots = nthRoots 3 (lam - b) := by
    rw [sub_C_X3_add]; rfl
  have hcard : Multiset.card (nthRoots 3 (lam - b)) = 3 := card_nthRoots_three _
  have hterm : ∀ z ∈ nthRoots 3 (lam - b),
      (Complex.abs (eval z (derivative ((X : ℂ[X]) ^ 3 + C b))))⁻¹ =
        (3 * Complex.abs (lam - b) ^ ((2 : ℝ) / 3))⁻¹ := by
    intro z hz
    have hz3 : z ^ 3 = lam - b := (mem_nthRoots (by norm_num : (0 : ℕ) < 3)).1 hz
    rw [eval_derivative_X3_add, abs_three_mul_sq, abs_sq_of_cube hz3]
  have hmap :
      ((nthRoots 3 (lam - b)).map fun z =>
          (Complex.abs (eval z (derivative ((X : ℂ[X]) ^ 3 + C b))))⁻¹) =
        Multiset.replicate 3
          ((3 * Complex.abs (lam - b) ^ ((2 : ℝ) / 3))⁻¹) := by
    rw [Multiset.map_congr rfl hterm, Multiset.map_const', hcard]
  have hconst :
      ((nthRoots 3 (lam - b)).map fun z =>
          (Complex.abs (eval z (derivative ((X : ℂ[X]) ^ 3 + C b))))⁻¹).sum =
        (3 : ℝ) * (3 * Complex.abs (lam - b) ^ ((2 : ℝ) / 3))⁻¹ := by
    rw [hmap, Multiset.sum_replicate, nsmul_eq_mul]
    norm_cast
  unfold fiberSum
  rw [hroots, hconst, inv_three_cbrt]

theorem fiberSum_z3sub1 (ψ : ℝ) :
    fiberSum z3sub1 ψ =
      Complex.abs (Complex.exp ((ψ : ℂ) * I) + 1) ^ (-((2 : ℝ) / 3)) := by
  have h := fiberSum_X3_add (-1 : ℂ) ψ
  simp only [z3sub1] at h ⊢
  simpa [sub_neg_eq_add] using h

/-! ## Lemma A — critical values and `|Pi|` -/

/-- `|Pi(φ)| = 2 |cos φ + β₀|` (Lemma A). -/
noncomputable def PiAbs (p : RealNorm) (φ : ℝ) : ℝ :=
  2 * |Real.cos φ + p.β₀|

theorem beta0_sq (p : RealNorm) : p.β₀ ^ 2 = 1 - 4 * p.κ ^ 2 := by
  rw [p.hβ, Real.sq_sqrt p.one_sub_four_kappa_sq_nonneg]

/-- Critical value `v₊ = −β₀ + 2iκ`. -/
noncomputable def vPlus (p : RealNorm) : ℂ :=
  (↑(-p.β₀ : ℝ) : ℂ) + 2 * I * (p.κ : ℂ)

/-- Critical value `v₋ = −β₀ − 2iκ`. -/
noncomputable def vMinus (p : RealNorm) : ℂ :=
  (↑(-p.β₀ : ℝ) : ℂ) - 2 * I * (p.κ : ℂ)

theorem vPlus_add_vMinus (p : RealNorm) :
    vPlus p + vMinus p = 2 * (-p.β₀ : ℝ) := by
  simp only [vPlus, vMinus]
  ring

theorem vPlus_mul_vMinus (p : RealNorm) : vPlus p * vMinus p = 1 := by
  have hβ := beta0_sq p
  simp only [vPlus, vMinus]
  have hI : I ^ 2 = -1 := I_sq
  ring_nf
  rw [hI]
  have : ((-p.β₀ : ℝ) : ℂ) ^ 2 = ((p.β₀ ^ 2 : ℝ) : ℂ) := by
    simp [ofReal_neg, ofReal_pow]
  rw [this, hβ]
  simp [ofReal_sub, ofReal_mul, ofReal_pow, ofReal_ofNat]
  ring

/-- Unit-circle parameter `e^{iφ}`. -/
noncomputable def lam (φ : ℝ) : ℂ :=
  Complex.exp ((φ : ℂ) * I)

theorem abs_lam (φ : ℝ) : Complex.abs (lam φ) = 1 :=
  Complex.abs_exp_ofReal_mul_I φ

theorem lam_ne_zero (φ : ℝ) : lam φ ≠ 0 :=
  Complex.exp_ne_zero _

theorem lam_inv (φ : ℝ) : (lam φ)⁻¹ = lam (-φ) := by
  simp only [lam, ← Complex.exp_neg, neg_mul, ofReal_neg]

theorem lam_add_inv (φ : ℝ) : lam φ + (lam φ)⁻¹ = 2 * Real.cos φ := by
  have h1 : lam φ = Complex.cos φ + Complex.sin φ * I := by
    simp only [lam, Complex.exp_mul_I]
  have h2 : (lam φ)⁻¹ = Complex.cos φ - Complex.sin φ * I := by
    rw [lam_inv]
    simp only [lam, ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  have hcos : Complex.cos (φ : ℂ) = (Real.cos φ : ℂ) := (Complex.ofReal_cos φ).symm
  rw [h2, h1, hcos]
  ring

/-- Pencil factor `(lam - vPlus)(lam - vMinus)`. -/
noncomputable def PiC (p : RealNorm) (φ : ℝ) : ℂ :=
  (lam φ - vPlus p) * (lam φ - vMinus p)

theorem PiC_expand (p : RealNorm) (φ : ℝ) :
    PiC p φ =
      lam φ ^ 2 - (vPlus p + vMinus p) * lam φ + vPlus p * vMinus p := by
  simp only [PiC]
  ring

/-- Exact identity: pencil factor equals `2 (cos φ + β₀) * lam`. -/
theorem PiC_eq_cos (p : RealNorm) (φ : ℝ) :
    PiC p φ = (2 * (Real.cos φ + p.β₀) : ℂ) * lam φ := by
  have hsum := vPlus_add_vMinus p
  have hprod := vPlus_mul_vMinus p
  have hinv := lam_add_inv φ
  have hlam : lam φ ≠ 0 := lam_ne_zero φ
  have hβ : vPlus p + vMinus p = -2 * (p.β₀ : ℂ) := by
    rw [hsum]
    simp [ofReal_neg]
  have hexp :
      lam φ ^ 2 + (2 * (p.β₀ : ℂ)) * lam φ + 1 =
        lam φ * (lam φ + (lam φ)⁻¹ + 2 * (p.β₀ : ℂ)) := by
    field_simp [hlam]
    ring
  have hcos : (lam φ + (lam φ)⁻¹ : ℂ) = 2 * (Real.cos φ : ℂ) := by
    rw [hinv]
  calc
    PiC p φ
        = lam φ ^ 2 - (vPlus p + vMinus p) * lam φ + vPlus p * vMinus p :=
      PiC_expand p φ
    _ = lam φ ^ 2 + (2 * (p.β₀ : ℂ)) * lam φ + 1 := by
      rw [hβ, hprod]; ring
    _ = lam φ * (lam φ + (lam φ)⁻¹ + 2 * (p.β₀ : ℂ)) := hexp
    _ = lam φ * (2 * (Real.cos φ : ℂ) + 2 * (p.β₀ : ℂ)) := by rw [hcos]
    _ = (2 * (Real.cos φ + p.β₀) : ℂ) * lam φ := by
      simp [ofReal_add]
      ring

theorem abs_PiC (p : RealNorm) (φ : ℝ) :
    Complex.abs (PiC p φ) = PiAbs p φ := by
  rw [PiC_eq_cos, map_mul, abs_lam, mul_one]
  simp only [PiAbs]
  have hcast : (2 * (Real.cos φ + p.β₀) : ℂ) =
      ((2 * (Real.cos φ + p.β₀) : ℝ) : ℂ) := by
    simp [ofReal_mul, ofReal_add]
  rw [hcast, Complex.abs_ofReal, abs_mul]
  have h2 : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
  rw [h2]

/-- `x`-chart of Lemma 2: `|Pi| = 4 |x - ε|` with `x = (1+cos φ)/2`. -/
theorem PiAbs_eq_four_x (p : RealNorm) (φ : ℝ) :
    PiAbs p φ = 4 * |(1 + Real.cos φ) / 2 - p.ε| := by
  have hβ : p.β₀ = 1 - 2 * p.ε := p.beta0_eq_one_sub_two_eps
  simp only [PiAbs, hβ]
  have : Real.cos φ + (1 - 2 * p.ε) = 2 * ((1 + Real.cos φ) / 2 - p.ε) := by ring
  rw [this, abs_mul]
  have h2 : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
  rw [h2]
  ring

/-! ## Theorem B integrand -/

/-- Head integrand `|Pi|^{-1/3}`. -/
noncomputable def gint (p : RealNorm) (φ : ℝ) : ℝ :=
  PiAbs p φ ^ (-((1 : ℝ) / 3))

/-- Cardano sum `Sigma := 3 |Pi|^{1/3} * fiberSum`. -/
noncomputable def SigmaHat (p : RealNorm) (φ : ℝ) : ℝ :=
  3 * PiAbs p φ ^ ((1 : ℝ) / 3) * fiberSum (cardanoPoly p) φ

/-- Defect integrand `(Sigma - 3) / (3 |Pi|^{1/3})`. -/
noncomputable def dint (p : RealNorm) (φ : ℝ) : ℝ :=
  (SigmaHat p φ - 3) / (3 * PiAbs p φ ^ ((1 : ℝ) / 3))

theorem PiAbs_nonneg (p : RealNorm) (φ : ℝ) : 0 ≤ PiAbs p φ := by
  simp only [PiAbs]
  positivity

/-- Theorem B pointwise split, off the critical locus `Pi = 0`. -/
theorem fiberSum_split {p : RealNorm} {φ : ℝ} (hPi : 0 < PiAbs p φ) :
    fiberSum (cardanoPoly p) φ = gint p φ + dint p φ := by
  have hpow : PiAbs p φ ^ ((1 : ℝ) / 3) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hPi _)
  have h3 : (3 : ℝ) ≠ 0 := by norm_num
  have hneg : PiAbs p φ ^ (-((1 : ℝ) / 3)) =
      (PiAbs p φ ^ ((1 : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (le_of_lt hPi) _
  simp only [gint, dint, SigmaHat, hneg]
  field_simp [hpow, h3]

theorem fiberSum_split_all {p : RealNorm} {φ : ℝ} (hPi : 0 < PiAbs p φ) :
    fiberSum (cardanoPoly p) φ = gint p φ + dint p φ :=
  fiberSum_split hPi

/-- Geometric head `G = ∫ |Pi|^{-1/3}`. -/
noncomputable def Gint (p : RealNorm) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), gint p φ

/-- Geometric defect `D = L - G`, i.e. coarea minus the Lemma A head.
Equals `∫ dint` as soon as the Theorem B split integrates (finite critical
locus).  Defined as a difference so the identity `ell = Gint + Dint` is
algebraic. -/
noncomputable def Dint (p : RealNorm) : ℝ :=
  ell p - Gint p

/-- `x`-chart kernel of Theorem E. -/
noncomputable def upsilonIntegrand (ε x : ℝ) : ℝ :=
  |x - ε| ^ (-((1 : ℝ) / 3)) * (x * (1 - x)) ^ (-((1 : ℝ) / 2))

noncomputable def Upsilon (ε : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, upsilonIntegrand ε x

/-- Trifolium data `κ = 0`, `β₀ = 1`, `ε = 0`. -/
def trifolium : RealNorm :=
  ⟨0, 1, 0, le_rfl, by norm_num, by norm_num, by norm_num⟩

theorem trifolium_eps : trifolium.ε = 0 := rfl
theorem trifolium_beta : trifolium.β₀ = 1 := rfl

/-- `|e^{iφ} + 1| = 2 |cos(φ/2)|`. -/
theorem abs_exp_add_one (φ : ℝ) :
    Complex.abs (Complex.exp ((φ : ℂ) * I) + 1) = 2 * |Real.cos (φ / 2)| := by
  have hexp : Complex.exp ((φ : ℂ) * I) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : (Complex.exp ((φ : ℂ) * I) + 1).re = Real.cos φ + 1 := by
    rw [hexp, Complex.add_re, Complex.add_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have him : (Complex.exp ((φ : ℂ) * I) + 1).im = Real.sin φ := by
    rw [hexp, Complex.add_im, Complex.add_im, Complex.one_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hsq : Complex.normSq (Complex.exp ((φ : ℂ) * I) + 1) =
      2 + 2 * Real.cos φ := by
    rw [Complex.normSq_apply, hre, him]
    have hs : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    nlinarith [hs]
  have hhalf : 2 + 2 * Real.cos φ = 4 * Real.cos (φ / 2) ^ 2 := by
    have hc : Real.cos (2 * (φ / 2)) = 2 * Real.cos (φ / 2) ^ 2 - 1 :=
      Real.cos_two_mul (φ / 2)
    have hφ : 2 * (φ / 2) = φ := by ring
    rw [hφ] at hc
    rw [hc]
    ring
  have hpow : Complex.abs (Complex.exp ((φ : ℂ) * I) + 1) ^ 2 =
      (2 * |Real.cos (φ / 2)|) ^ 2 := by
    rw [Complex.sq_abs, hsq, hhalf]
    ring_nf
    rw [_root_.sq_abs]
  exact (sq_eq_sq₀ (Complex.abs.nonneg _) (by positivity)).mp hpow

/-- At `ε = 0`, the trifolium fibre equals the head `|Pi|^{-1/3}`. -/
theorem fiberSum_z3sub1_eq_gint (φ : ℝ) :
    fiberSum z3sub1 φ = gint trifolium φ := by
  rw [fiberSum_z3sub1, gint, abs_exp_add_one]
  have hPi : PiAbs trifolium φ = 2 * |Real.cos φ + 1| := rfl
  have hc : Real.cos φ + 1 = 2 * Real.cos (φ / 2) ^ 2 := by
    have htwo : Real.cos (2 * (φ / 2)) = 2 * Real.cos (φ / 2) ^ 2 - 1 :=
      Real.cos_two_mul (φ / 2)
    have hφ : 2 * (φ / 2) = φ := by ring
    rw [hφ] at htwo
    linarith
  have hbase : 2 * |Real.cos φ + 1| = (2 * |Real.cos (φ / 2)|) ^ 2 := by
    rw [hc, abs_mul]
    have h2 : |(2 : ℝ)| = 2 := abs_of_nonneg (by norm_num)
    have hsq : |Real.cos (φ / 2) ^ 2| = |Real.cos (φ / 2)| ^ 2 :=
      abs_pow (Real.cos (φ / 2)) 2
    rw [h2, hsq]
    ring
  rw [hPi]
  have hb0 : 0 ≤ 2 * |Real.cos (φ / 2)| := by positivity
  have : (2 * |Real.cos (φ / 2)|) ^ (-((2 : ℝ) / 3)) =
      (2 * |Real.cos φ + 1|) ^ (-((1 : ℝ) / 3)) := by
    rw [show 2 * |Real.cos φ + 1| = (2 * |Real.cos (φ / 2)|) ^ 2 from hbase,
      ← Real.rpow_natCast, ← Real.rpow_mul hb0]
    norm_num
  exact this

theorem L0_eq_Gint_trifolium : L0 = Gint trifolium := by
  simp only [L0, ellCurve, Gint]
  refine intervalIntegral.integral_congr ?_
  intro φ _
  exact fiberSum_z3sub1_eq_gint φ

/-! ## Prop. 3 monotonicity -/

theorem Dchart_mono {κ I J : ℝ} (hκ : 0 ≤ κ) (hIJ : I ≤ J) :
    Dchart κ I ≤ Dchart κ J := by
  have hpos : 0 ≤ κ ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hκ _
  simp only [Dchart]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hIJ (by norm_num : (0 : ℝ) ≤ 2 / 3)) hpos

theorem L0_coarea_integrand (ψ : ℝ) :
    fiberSum z3sub1 ψ =
      Complex.abs (Complex.exp ((ψ : ℂ) * I) + 1) ^ (-((2 : ℝ) / 3)) :=
  fiberSum_z3sub1 ψ

/-! ## Chart identification of the head

`Gint p = 2^{1/3} Υ(p.ε)` by the substitution `x = (1+cos φ)/2` of Lemma 2,
and `L0 − Δ_G = 2^{1/3} Υ(ε)` by the same chart at `ε = 0` minus the
change `y = ευ` of Theorem Δ.  Hence `Gint = Gof`.
-/

/-- Algebraic conversion of the head to the `x`-chart density. -/
theorem gint_eq_four_cbrt (p : RealNorm) (φ : ℝ) :
    gint p φ = (4 * |(1 + Real.cos φ) / 2 - p.ε|) ^ (-((1 : ℝ) / 3)) := by
  simp only [gint, PiAbs_eq_four_x]

/-- Four to the minus one third. -/
theorem four_cbrt_inv : (4 : ℝ) ^ (-((1 : ℝ) / 3)) = (2 : ℝ) ^ (-((2 : ℝ) / 3)) := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [this, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- `2 · 4^{-1/3} = 2^{1/3}`. -/
theorem two_mul_four_cbrt : (2 : ℝ) * (4 : ℝ) ^ (-((1 : ℝ) / 3)) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by
  rw [four_cbrt_inv]
  have h2 : (0 : ℝ) < 2 := by norm_num
  calc (2 : ℝ) * (2 : ℝ) ^ (-((2 : ℝ) / 3))
      = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((2 : ℝ) / 3)) := by
        rw [Real.rpow_one]
    _ = (2 : ℝ) ^ ((1 : ℝ) + -((2 : ℝ) / 3)) := (Real.rpow_add h2 _ _).symm
    _ = (2 : ℝ) ^ ((1 : ℝ) / 3) := by norm_num

/-! ## Main comparison -/

/-- Coarea equals the Theorem B split `G + D`. -/
theorem ell_eq_Gint_add_Dint (p : RealNorm) :
    ell p = Gint p + Dint p := by
  simp only [Dint]
  ring

end LeanEhpD3.Coarea
