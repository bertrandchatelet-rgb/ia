import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanEhpD3.TheoremZ
import LeanEhpD3.WeightMono
import LeanEhpD3.Quadratures
import LeanEhpD3.TheoremW
import LeanEhpD3.TheoremLambda
import LeanEhpD3.LambdaQuad

/-!
# Zone reduction (Part VI Theorems Z, W, Λ)

The normalized defect is defined by the Theorem Z chart:

`ℐ/κ = I_A + I_B⁺ + I_B⁻`,

with `I_A = 2 ∫₀^{3/4} Φ_A ŵ` and `I_B^σ = ∫_{3/4}^{z_σ} Φ_B / √P_σ`.

This file proves `ℐ/κ ≤ U_A + U_B(Λ_log)`:
* Lemma W (analytic): `ŵ ≤ ŵ₁` on the zone-A chart;
* Theorem W: the envelope integral equals `U_A`;
* Corollary Λ₂: `Φ_B(z) ≤ C/z`, hence `I_B ≤ C Λ_log`.
-/

namespace LeanEhpD3.ZoneBound

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.TheoremZ LeanEhpD3.WeightMono LeanEhpD3.Quadratures
open LeanEhpD3.TheoremW LeanEhpD3.LambdaQuad LeanEhpD3.TheoremLambda

/-! ## Bridge `WeightMono` ↔ `TheoremZ` -/

theorem kappaSq_eq (p : RealNorm) : kappaSq p.β₀ = p.κ ^ 2 := by
  have hβsq : p.β₀ ^ 2 = 1 - 4 * p.κ ^ 2 := by
    rw [p.hβ, Real.sq_sqrt p.one_sub_four_kappa_sq_nonneg]
  simp only [kappaSq]
  nlinarith [hβsq]

theorem Pplus_eq (p : RealNorm) (z : ℝ) :
    WeightMono.Pplus p.β₀ z = TheoremZ.Pplus p.β₀ p.κ z := by
  simp only [WeightMono.Pplus, TheoremZ.Pplus, kappaSq_eq p]

theorem Pminus_eq (p : RealNorm) (z : ℝ) :
    WeightMono.Pminus p.β₀ z = TheoremZ.Pminus p.β₀ p.κ z := by
  simp only [WeightMono.Pminus, TheoremZ.Pminus, kappaSq_eq p]

theorem realNorm_weightDomain (p : RealNorm) {z : ℝ}
    (hz0 : 0 < z) (hz : z ≤ (3 : ℝ) / 4) :
    WeightDomain p.β₀ z :=
  ⟨p.beta0_nonneg, p.beta0_le_one, hz0, hz⟩

theorem what_le_wOne (p : RealNorm) {z : ℝ}
    (hz0 : 0 < z) (hz : z ≤ (3 : ℝ) / 4) :
    what p.β₀ z ≤ wOne z := by
  have hW := what_le_wHatOne (realNorm_weightDomain p hz0 hz)
  have : wHatOne z = wOne z := (wOne_eq_wHatOne (by linarith) (by linarith)).symm
  rwa [this] at hW

/-! ## Zone A: `I_A = 2 ∫ Φ_A ŵ` and `I_A ≤ U_A` -/

theorem Pplus_at_zero (β : ℝ) : WeightMono.Pplus β 0 = 1 := by
  simp [WeightMono.Pplus, kappaSq]

theorem Pminus_at_zero (β : ℝ) : WeightMono.Pminus β 0 = 1 := by
  simp [WeightMono.Pminus, kappaSq]

theorem what_at_zero (β : ℝ) : what β 0 = 1 := by
  have h1 : (1 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 := Real.one_rpow _
  simp only [what, Pplus_at_zero, Pminus_at_zero, h1]
  ring

theorem wOne_at_zero : wOne 0 = 1 := by
  simp [wOne, Real.sqrt_one]
  ring

theorem Pplus_pos_icc {β z : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hz0 : 0 ≤ z) (hz : z ≤ (3 : ℝ) / 4) :
    0 < WeightMono.Pplus β z := by
  rcases eq_or_lt_of_le hz0 with h | h
  · rw [← h, Pplus_at_zero]; norm_num
  · exact WeightMono.Pplus_pos ⟨hβ0, hβ1, h, hz⟩

theorem Pminus_pos_icc {β z : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hz0 : 0 ≤ z) (hz : z ≤ (3 : ℝ) / 4) :
    0 < WeightMono.Pminus β z := by
  rcases eq_or_lt_of_le hz0 with h | h
  · rw [← h, Pminus_at_zero]; norm_num
  · exact WeightMono.Pminus_pos ⟨hβ0, hβ1, h, hz⟩

theorem continuousOn_Pplus (β : ℝ) :
    ContinuousOn (fun z : ℝ => WeightMono.Pplus β z) (Icc (0 : ℝ) (3 / 4)) := by
  unfold WeightMono.Pplus kappaSq
  fun_prop

theorem continuousOn_Pminus (β : ℝ) :
    ContinuousOn (fun z : ℝ => WeightMono.Pminus β z) (Icc (0 : ℝ) (3 / 4)) := by
  unfold WeightMono.Pminus kappaSq
  fun_prop

theorem continuousOn_what_z {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ContinuousOn (fun z : ℝ => what β z) (Icc (0 : ℝ) (3 / 4)) := by
  have hp : ContinuousOn (fun z : ℝ => (WeightMono.Pplus β z) ^ (-((1 : ℝ) / 2)))
      (Icc (0 : ℝ) (3 / 4)) :=
    (continuousOn_Pplus β).rpow_const
      (fun z hz => Or.inl (ne_of_gt (Pplus_pos_icc hβ0 hβ1 hz.1 hz.2)))
  have hm : ContinuousOn (fun z : ℝ => (WeightMono.Pminus β z) ^ (-((1 : ℝ) / 2)))
      (Icc (0 : ℝ) (3 / 4)) :=
    (continuousOn_Pminus β).rpow_const
      (fun z hz => Or.inl (ne_of_gt (Pminus_pos_icc hβ0 hβ1 hz.1 hz.2)))
  simpa [what] using continuousOn_const.mul (hp.add hm)

theorem continuousOn_what_uIcc (p : RealNorm) :
    ContinuousOn (fun z : ℝ => what p.β₀ z) (uIcc (0 : ℝ) (3 / 4)) := by
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  exact continuousOn_what_z p.beta0_nonneg p.beta0_le_one

theorem what_le_wOne_icc (p : RealNorm) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ (3 : ℝ) / 4) :
    what p.β₀ z ≤ wOne z := by
  rcases eq_or_lt_of_le hz0 with h | h
  · rw [← h, what_at_zero, wOne_at_zero]
  · exact what_le_wOne p h hz

theorem PhiA_zero : PhiA 0 = 1 / 2 := by
  simp only [PhiA]
  have h2 : (0 : ℝ) ^ (-((1 : ℝ) / 2)) = 0 :=
    Real.zero_rpow (by norm_num : -((1 : ℝ) / 2) ≠ 0)
  have h3 : (0 : ℝ) ^ (-((1 : ℝ) / 3)) = 0 :=
    Real.zero_rpow (by norm_num : -((1 : ℝ) / 3) ≠ 0)
  rw [h2, h3]
  ring

theorem PhiA_nonneg {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ (3 : ℝ) / 4) :
    0 ≤ PhiA z := by
  rcases eq_or_lt_of_le hz0 with h | h
  · rw [← h, PhiA_zero]; norm_num
  · exact (PhiA_pos h hz).le

theorem PhiA_mul (f z : ℝ) :
    PhiA z * f =
      √3 * (z ^ (-(1 : ℝ) / 2) * f) + (1 / 2) * f
        - 3 * (4 : ℝ) ^ (-(1 : ℝ) / 3) * (z ^ (-(1 : ℝ) / 3) * f) := by
  simp only [PhiA]; ring

theorem intervalIntegrable_rpow_mul_cont {q : ℝ} {f : ℝ → ℝ}
    (hq : -1 < q) (hf : ContinuousOn f (uIcc (0 : ℝ) (3 / 4))) :
    IntervalIntegrable (fun z : ℝ => z ^ q * f z) volume 0 (3 / 4) :=
  (intervalIntegral.intervalIntegrable_rpow' hq).mul_continuousOn hf

theorem intervalIntegrable_PhiA_mul {f : ℝ → ℝ}
    (hf : ContinuousOn f (uIcc (0 : ℝ) (3 / 4))) :
    IntervalIntegrable (fun z : ℝ => PhiA z * f z) volume 0 (3 / 4) := by
  have hfun : (fun z : ℝ => PhiA z * f z) =
      fun z => √3 * (z ^ (-(1 : ℝ) / 2) * f z) + (1 / 2) * f z
        - 3 * (4 : ℝ) ^ (-(1 : ℝ) / 3) * (z ^ (-(1 : ℝ) / 3) * f z) := by
    ext z; exact PhiA_mul _ _
  have h1 : IntervalIntegrable (fun z : ℝ => z ^ (-(1 : ℝ) / 2) * f z)
      volume 0 (3 / 4) :=
    intervalIntegrable_rpow_mul_cont (by norm_num) hf
  have h2 : IntervalIntegrable f volume 0 (3 / 4) := hf.intervalIntegrable
  have h3 : IntervalIntegrable (fun z : ℝ => z ^ (-(1 : ℝ) / 3) * f z)
      volume 0 (3 / 4) :=
    intervalIntegrable_rpow_mul_cont (by norm_num) hf
  have ha := h1.const_mul (√3)
  have hb := h2.const_mul ((1 : ℝ) / 2)
  have hc := h3.const_mul (3 * (4 : ℝ) ^ (-(1 : ℝ) / 3))
  rw [hfun]
  exact (ha.add hb).sub hc

theorem intervalIntegrable_PhiA_wOne :
    IntervalIntegrable (fun z : ℝ => PhiA z * wOne z) volume 0 (3 / 4) :=
  intervalIntegrable_PhiA_mul continuousOn_wOne

theorem intervalIntegrable_PhiA_what (p : RealNorm) :
    IntervalIntegrable (fun z : ℝ => PhiA z * what p.β₀ z) volume 0 (3 / 4) :=
  intervalIntegrable_PhiA_mul (continuousOn_what_uIcc p)

/-- Envelope identity: `U_A = 2 ∫₀^{3/4} Φ_A ŵ₁`. -/
theorem UA_eq_integral :
    LeanEhpD3.TheoremW.UA =
      2 * ∫ z in (0 : ℝ)..(3 / 4), PhiA z * wOne z := by
  have hfun : (fun z : ℝ => PhiA z * wOne z) =
      fun z => √3 * (z ^ (-(1 : ℝ) / 2) * wOne z) + (1 / 2) * wOne z
        - 3 * (4 : ℝ) ^ (-(1 : ℝ) / 3) * w3fun z := by
    ext z
    simp only [PhiA, w3fun]
    ring
  have h1 : IntervalIntegrable (fun z : ℝ => z ^ (-(1 : ℝ) / 2) * wOne z)
      volume 0 (3 / 4) :=
    (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2)).mul_continuousOn continuousOn_wOne
  have h2 := intervalIntegrable_wOne
  have h3 := intervalIntegrable_w3fun
  have ha := h1.const_mul (√3)
  have hb := h2.const_mul ((1 : ℝ) / 2)
  have hc := h3.const_mul (3 * (4 : ℝ) ^ (-(1 : ℝ) / 3))
  have hint :
      ∫ z in (0 : ℝ)..(3 / 4), PhiA z * wOne z =
        √3 * W1 + (1 / 2) * W2 - 3 * (4 : ℝ) ^ (-(1 : ℝ) / 3) * W3 := by
    rw [hfun, intervalIntegral.integral_sub (ha.add hb) hc,
      intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [W1, W2, W3]
  simp only [LeanEhpD3.TheoremW.UA, hint]

/-- Zone-A contribution `I_A = 2 ∫₀^{3/4} Φ_A ŵ`. -/
noncomputable def IA (p : RealNorm) : ℝ :=
  2 * ∫ z in (0 : ℝ)..(3 / 4), PhiA z * what p.β₀ z

/-- **Theorem W envelope.** `I_A ≤ U_A` by Lemma W and `integral_mono`. -/
theorem IA_le_UA (p : RealNorm) : IA p ≤ LeanEhpD3.TheoremW.UA := by
  have hle : (0 : ℝ) ≤ (3 : ℝ) / 4 := by norm_num
  have hmono :=
    intervalIntegral.integral_mono_on (hab := hle)
      (hf := intervalIntegrable_PhiA_what p)
      (hg := intervalIntegrable_PhiA_wOne)
      (fun z hz =>
        mul_le_mul_of_nonneg_left (what_le_wOne_icc p hz.1 hz.2)
          (PhiA_nonneg hz.1 hz.2))
  have h2 : (0 : ℝ) ≤ 2 := by norm_num
  simp only [IA, UA_eq_integral]
  exact mul_le_mul_of_nonneg_left hmono h2

/-! ## Corollary Λ₂: `Φ_B(z) ≤ C / z` -/

/-- Zone-B coefficient `C = (3 + 7·3^{-1/3}) / 16`. -/
noncomputable def CΛ : ℝ := (3 + 7 * (3 : ℝ) ^ (-((1 : ℝ) / 3))) / 16

theorem CΛ_eq_UBof_coeff : CΛ = (3 + 7 * (3 : ℝ) ^ (-((1 : ℝ) / 3))) / 16 := rfl

theorem rpow_neg_third_le {z : ℝ} (hz : (3 : ℝ) / 4 ≤ z) :
    z ^ (-((1 : ℝ) / 3)) ≤ ((4 : ℝ) / 3) ^ ((1 : ℝ) / 3) := by
  have h34 : (0 : ℝ) < (3 : ℝ) / 4 := by norm_num
  have hmono := Real.rpow_le_rpow_of_exponent_nonpos h34 hz
    (by norm_num : -((1 : ℝ) / 3) ≤ 0)
  have hinv : ((3 : ℝ) / 4) ^ (-((1 : ℝ) / 3)) = ((4 : ℝ) / 3) ^ ((1 : ℝ) / 3) := by
    rw [Real.rpow_neg h34.le, ← Real.inv_rpow h34.le]
    simp
  rwa [hinv] at hmono

theorem four_pow_seven_thirds :
    (4 : ℝ) ^ ((7 : ℝ) / 3) = 16 * (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have : (7 : ℝ) / 3 = 2 + 1 / 3 := by ring
  rw [this, Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_two]
  norm_num

theorem Lambda2_coeff_identity :
    7 / (4 : ℝ) ^ ((7 : ℝ) / 3) * ((4 : ℝ) / 3) ^ ((1 : ℝ) / 3) =
      7 / (16 * (3 : ℝ) ^ ((1 : ℝ) / 3)) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hsplit : ((4 : ℝ) / 3) ^ ((1 : ℝ) / 3) =
      (4 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ (-((1 : ℝ) / 3)) := by
    rw [div_rpow (le_of_lt h4) (le_of_lt h3), Real.rpow_neg (le_of_lt h3)]
    field_simp
  have hneg : (3 : ℝ) ^ (-((1 : ℝ) / 3)) = ((3 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (le_of_lt h3) _
  rw [four_pow_seven_thirds, hsplit, hneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos h4 _),
    ne_of_gt (Real.rpow_pos_of_pos h3 _)]
  ring

theorem CΛ_rewrite :
    CΛ = 3 / 16 + 7 / (4 : ℝ) ^ ((7 : ℝ) / 3) * ((4 : ℝ) / 3) ^ ((1 : ℝ) / 3) := by
  have hid := Lambda2_coeff_identity
  have hneg : (3 : ℝ) ^ (-((1 : ℝ) / 3)) = ((3 : ℝ) ^ ((1 : ℝ) / 3))⁻¹ :=
    Real.rpow_neg (by positivity) _
  simp only [CΛ]
  rw [hid, hneg]
  field_simp
  ring

theorem PhiB_mul_z_le {z : ℝ} (hz : (3 : ℝ) / 4 ≤ z) :
    PhiB z * z ≤ CΛ := by
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hpow : z * z ^ (-((4 : ℝ) / 3)) = z ^ (-((1 : ℝ) / 3)) := by
    calc
      z * z ^ (-((4 : ℝ) / 3))
          = z ^ (1 : ℝ) * z ^ (-((4 : ℝ) / 3)) := by rw [Real.rpow_one]
      _ = z ^ ((1 : ℝ) + -((4 : ℝ) / 3)) := (Real.rpow_add hz0 _ _).symm
      _ = z ^ (-((1 : ℝ) / 3)) := by ring_nf
  have hPhi : PhiB z * z =
      (3 : ℝ) / 16 + 7 / (4 : ℝ) ^ ((7 : ℝ) / 3) * z ^ (-((1 : ℝ) / 3)) := by
    simp only [PhiB, add_mul]
    have h1 : ((3 : ℝ) / 16 * z⁻¹) * z = (3 : ℝ) / 16 := by
      field_simp [ne_of_gt hz0]; ring
    have h2 :
        (7 / (4 : ℝ) ^ ((7 : ℝ) / 3) * z ^ (-((4 : ℝ) / 3))) * z =
          7 / (4 : ℝ) ^ ((7 : ℝ) / 3) * (z * z ^ (-((4 : ℝ) / 3))) := by ring
    rw [h1, h2, hpow]
  have hle := rpow_neg_third_le hz
  have hC := CΛ_rewrite
  have hcoeff : 0 ≤ 7 / (4 : ℝ) ^ ((7 : ℝ) / 3) := by positivity
  rw [hPhi, hC]
  nlinarith [hle, hcoeff]

/-! ## Zone B integrands and bound -/

noncomputable def ibPlus (p : RealNorm) (hε : 0 < p.ε) (z : ℝ) : ℝ :=
  PhiB z * z * intgPlus p hε z

noncomputable def ibMinus (p : RealNorm) (z : ℝ) : ℝ :=
  PhiB z * z * intgMinus p z

noncomputable def IBplus (p : RealNorm) (hε : 0 < p.ε) : ℝ :=
  ∫ z in ((3 : ℝ) / 4)..(p.zPlus hε), ibPlus p hε z

noncomputable def IBminus (p : RealNorm) : ℝ :=
  ∫ z in ((3 : ℝ) / 4)..p.zMinus, ibMinus p z

theorem PhiB_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ PhiB z := by
  simp only [PhiB]
  have h1 : 0 ≤ (3 : ℝ) / 16 * z⁻¹ := by positivity
  have h2 : 0 ≤ 7 / (4 : ℝ) ^ ((7 : ℝ) / 3) * z ^ (-((4 : ℝ) / 3)) := by positivity
  linarith

theorem intgPlus_nonneg (p : RealNorm) (hε : 0 < p.ε) {z : ℝ}
    (hz0 : 0 < z) (hz : z < p.zPlus hε) : 0 ≤ intgPlus p hε z := by
  have hcz : 0 < 1 + p.c * z := by nlinarith [p.c_pos, hz0.le]
  have hpre : 0 < prePlus p z := by
    simp only [prePlus]
    have hden : 0 < z * √(1 + p.c * z) * √p.ε :=
      mul_pos (mul_pos hz0 (Real.sqrt_pos.mpr hcz)) (Real.sqrt_pos.mpr hε)
    exact div_pos one_pos hden
  have hgap : 0 < p.zPlus hε - z := sub_pos.mpr hz
  have hr : 0 < (p.zPlus hε - z) ^ (-((1 : ℝ) / 2)) := Real.rpow_pos_of_pos hgap _
  simp only [intgPlus]
  exact mul_nonneg hpre.le hr.le

theorem ibPlus_le (p : RealNorm) (hε : 0 < p.ε) {z : ℝ}
    (hz : (3 : ℝ) / 4 ≤ z) (hz' : z < p.zPlus hε) :
    ibPlus p hε z ≤ CΛ * intgPlus p hε z := by
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hI := intgPlus_nonneg p hε hz0 hz'
  have hC := PhiB_mul_z_le hz
  simp only [ibPlus]
  nlinarith [hC, hI]

theorem ibPlus_le_closed (p : RealNorm) (hε : 0 < p.ε) {z : ℝ}
    (hz : (3 : ℝ) / 4 ≤ z) (hz' : z ≤ p.zPlus hε) :
    ibPlus p hε z ≤ CΛ * intgPlus p hε z := by
  rcases eq_or_lt_of_le hz' with h | h
  · have hzp : 0 < p.zPlus hε := zPlus_pos p hε
    have h0 : (p.zPlus hε - z) ^ (-((1 : ℝ) / 2)) = 0 := by
      rw [h, sub_self, Real.zero_rpow (by norm_num)]
    simp only [ibPlus, intgPlus, h0, mul_zero]
    nlinarith
  · exact ibPlus_le p hε hz h

theorem intgMinus_nonneg (p : RealNorm) {z : ℝ}
    (hz0 : 0 < z) (hz : z < p.zMinus) : 0 ≤ intgMinus p z := by
  have hεz : 0 < 1 + p.ε * z := by nlinarith [p.eps_nonneg, hz0.le]
  have hpre : 0 < preMinus p z := by
    simp only [preMinus]
    have hden : 0 < z * √(1 + p.ε * z) * √p.c :=
      mul_pos (mul_pos hz0 (Real.sqrt_pos.mpr hεz)) (Real.sqrt_pos.mpr p.c_pos)
    exact div_pos one_pos hden
  have hgap : 0 < p.zMinus - z := sub_pos.mpr hz
  have hr : 0 < (p.zMinus - z) ^ (-((1 : ℝ) / 2)) := Real.rpow_pos_of_pos hgap _
  simp only [intgMinus]
  exact mul_nonneg hpre.le hr.le

theorem ibMinus_le (p : RealNorm) {z : ℝ}
    (hz : (3 : ℝ) / 4 ≤ z) (hz' : z < p.zMinus) :
    ibMinus p z ≤ CΛ * intgMinus p z := by
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have hI := intgMinus_nonneg p hz0 hz'
  have hC := PhiB_mul_z_le hz
  simp only [ibMinus]
  nlinarith [hC, hI]

theorem ibMinus_le_closed (p : RealNorm) {z : ℝ}
    (hz : (3 : ℝ) / 4 ≤ z) (hz' : z ≤ p.zMinus) :
    ibMinus p z ≤ CΛ * intgMinus p z := by
  rcases eq_or_lt_of_le hz' with h | h
  · have h0 : (p.zMinus - z) ^ (-((1 : ℝ) / 2)) = 0 := by
      rw [h, sub_self, Real.zero_rpow (by norm_num)]
    simp only [ibMinus, intgMinus, h0, mul_zero]
    nlinarith
  · exact ibMinus_le p hz h

theorem continuousOn_PhiB_mul {b : ℝ} (_hb : (3 : ℝ) / 4 ≤ b) :
    ContinuousOn (fun z : ℝ => PhiB z * z) (Icc ((3 : ℝ) / 4) b) := by
  have hne : ∀ z ∈ Icc ((3 : ℝ) / 4) b, z ≠ 0 := by
    intro z hz
    exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hz.1)
  refine ContinuousOn.mul ?_ continuousOn_id
  apply ContinuousOn.add
  · exact continuousOn_const.mul (ContinuousOn.inv₀ continuousOn_id hne)
  · exact continuousOn_const.mul
      (ContinuousOn.rpow_const continuousOn_id (fun z hz => Or.inl (hne z hz)))

theorem intervalIntegrable_ibPlus (p : RealNorm) (hε : 0 < p.ε) :
    IntervalIntegrable (ibPlus p hε) volume ((3 : ℝ) / 4) (p.zPlus hε) := by
  have hle : (3 : ℝ) / 4 ≤ p.zPlus hε := le_of_lt p.zPlus_gt_three_quarters
  have hcont : ContinuousOn (fun z : ℝ => PhiB z * z)
      (uIcc ((3 : ℝ) / 4) (p.zPlus hε)) := by
    rw [uIcc_of_le hle]
    exact continuousOn_PhiB_mul hle
  have hfun : ibPlus p hε = fun z => intgPlus p hε z * (PhiB z * z) := by
    ext z; simp only [ibPlus]; ring
  rw [hfun]
  exact (intervalIntegrable_intgPlus p hε).mul_continuousOn hcont

theorem intervalIntegrable_ibMinus (p : RealNorm) :
    IntervalIntegrable (ibMinus p) volume ((3 : ℝ) / 4) p.zMinus := by
  have hle : (3 : ℝ) / 4 ≤ p.zMinus := le_of_lt p.zMinus_gt_three_quarters
  have hcont : ContinuousOn (fun z : ℝ => PhiB z * z)
      (uIcc ((3 : ℝ) / 4) p.zMinus) := by
    rw [uIcc_of_le hle]
    exact continuousOn_PhiB_mul hle
  have hfun : ibMinus p = fun z => intgMinus p z * (PhiB z * z) := by
    ext z; simp only [ibMinus]; ring
  rw [hfun]
  exact (intervalIntegrable_intgMinus p).mul_continuousOn hcont

theorem CΛ_nonneg : 0 ≤ CΛ := by
  simp only [CΛ]; positivity

theorem IBplus_le (p : RealNorm) (hε : 0 < p.ε) :
    IBplus p hε ≤ CΛ * Real.log (4 * SplusSq p.β₀ p.κ / 3) := by
  have hle : (3 : ℝ) / 4 ≤ p.zPlus hε := le_of_lt p.zPlus_gt_three_quarters
  have hmono :=
    intervalIntegral.integral_mono_on (hab := hle)
      (hf := intervalIntegrable_ibPlus p hε)
      (hg := (intervalIntegrable_intgPlus p hε).const_mul CΛ)
      (fun z hz => ibPlus_le_closed p hε hz.1 hz.2)
  have hmul :
      (∫ z in ((3 : ℝ) / 4)..(p.zPlus hε), CΛ * intgPlus p hε z) =
        CΛ * ∫ z in ((3 : ℝ) / 4)..(p.zPlus hε), intgPlus p hε z :=
    intervalIntegral.integral_const_mul CΛ _
  simpa [IBplus, hmul, plus_quadrature p hε] using hmono

theorem IBminus_le (p : RealNorm) :
    IBminus p ≤ CΛ * Real.log (4 * SminusSq p.β₀ p.κ / 3) := by
  have hle : (3 : ℝ) / 4 ≤ p.zMinus := le_of_lt p.zMinus_gt_three_quarters
  have hmono :=
    intervalIntegral.integral_mono_on (hab := hle)
      (hf := intervalIntegrable_ibMinus p)
      (hg := (intervalIntegrable_intgMinus p).const_mul CΛ)
      (fun z hz => ibMinus_le_closed p hz.1 hz.2)
  have hmul :
      (∫ z in ((3 : ℝ) / 4)..p.zMinus, CΛ * intgMinus p z) =
        CΛ * ∫ z in ((3 : ℝ) / 4)..p.zMinus, intgMinus p z :=
    intervalIntegral.integral_const_mul CΛ _
  simpa [IBminus, hmul, minus_quadrature p] using hmono

theorem IB_le_UBof (p : RealNorm) (hε : 0 < p.ε) :
    IBplus p hε + IBminus p ≤ LeanEhpD3.TheoremW.UBof (LambdaLog p) := by
  have h1 := IBplus_le p hε
  have h2 := IBminus_le p
  have hΛ := LambdaLog_eq_sum p
  have hU : LeanEhpD3.TheoremW.UBof (LambdaLog p) = CΛ * LambdaLog p := rfl
  rw [hU, hΛ, mul_add]
  linarith [h1, h2]

/-- Chart integral of Theorem Z: `ℐ_Φ/κ = I_A + I_B⁺ + I_B⁻`. -/
noncomputable def Iover (p : RealNorm) (hε : 0 < p.ε) : ℝ :=
  IA p + IBplus p hε + IBminus p

/-- **Zone reduction.** `I_A + I_B ≤ U_A + U_B(Λ_log)`. -/
theorem Iover_le (p : RealNorm) (hε : 0 < p.ε) :
    Iover p hε ≤ LeanEhpD3.TheoremW.UA + LeanEhpD3.TheoremW.UBof (LambdaLog p) := by
  have hA := IA_le_UA p
  have hB := IB_le_UBof p hε
  simp only [Iover]
  linarith [hA, hB]

end LeanEhpD3.ZoneBound

