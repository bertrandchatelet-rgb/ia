import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaPrimeClose
import LeanEhpD3.DeltaPrimeAsm
import LeanEhpD3.DeltaPrimeId
import LeanEhpD3.DeltaPrimeE
import LeanEhpD3.BetaBound
import LeanEhpD3.LemmaPsi
import LeanEhpD3.V1

/-!
# Theorem Δ′: `M(ε) ≥ B − 2 ε^{5/6}` on `(0,1/5]`
-/

namespace LeanEhpD3.DeltaPrimeM

open Real MeasureTheory Set intervalIntegral
open LeanEhpD3.DeltaPrime LeanEhpD3.DeltaPrimeClose
open LeanEhpD3.DeltaPrimeAsm LeanEhpD3.DeltaPrimeId
open LeanEhpD3.BetaBound LeanEhpD3.LemmaPsi
open LeanEhpD3.DeltaPrimeE LeanEhpD3.V1

theorem Mweight_ge_one {ε υ : ℝ} (hε : 0 < ε) (hυ : 0 ≤ υ) (h : ε * υ < 1) :
    (1 : ℝ) ≤ Mweight ε υ := by
  have hpos : 0 < 1 - ε * υ := by linarith
  have hle : 1 - ε * υ ≤ 1 := by
    have : 0 ≤ ε * υ := mul_nonneg hε.le hυ
    linarith
  have : (1 : ℝ) ^ (-((1 : ℝ) / 2)) ≤ (1 - ε * υ) ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_nonpos hpos hle (by norm_num)
  simpa [Mweight, Real.one_rpow] using this

theorem absN_le_two_pow {υ : ℝ} (hυ : (2 : ℝ) ≤ υ) :
    |Nfun υ| ≤ 2 * υ ^ (-((11 : ℝ) / 6)) :=
  absN_le hυ

theorem Mweight_sub_one_le {ε υ : ℝ} (hε : 0 < ε) (hυ : 0 ≤ υ)
    (hs : ε * υ ≤ 1 / 2) :
    Mweight ε υ - 1 ≤ Real.sqrt 2 * (ε * υ) := by
  set s := ε * υ
  have hs0 : 0 ≤ s := mul_nonneg hε.le hυ
  have hs1 : s < 1 := by linarith
  by_cases hz : s = 0
  · have hs00 : ε * υ = 0 := hz
    simp only [Mweight, hs00, sub_zero, Real.one_rpow, sub_self]
    exact mul_nonneg (sqrt_nonneg _) hs0
  have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hz)
  let f : ℝ → ℝ := fun t => (1 - t) ^ (-((1 : ℝ) / 2))
  let f' : ℝ → ℝ := fun t => ((1 : ℝ) / 2) * (1 - t) ^ (-((3 : ℝ) / 2))
  have hcont : ContinuousOn f (Icc 0 s) := by
    unfold f
    apply ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
    intro t ht
    exact Or.inl (by linarith [ht.2, hs1] : (1 : ℝ) - t ≠ 0)
  have hderiv : ∀ t ∈ Ioo 0 s, HasDerivAt f (f' t) t := by
    intro t ht
    have ht1 : t < 1 := lt_trans ht.2 hs1
    have h1t : 0 < 1 - t := by linarith
    have hconst :=
      Real.hasDerivAt_rpow_const (p := -((1 : ℝ) / 2)) (x := 1 - t)
        (Or.inl (ne_of_gt h1t))
    have hexp : -((1 : ℝ) / 2) - 1 = -((3 : ℝ) / 2) := by ring
    have hconst' :
        HasDerivAt (fun x : ℝ => x ^ (-((1 : ℝ) / 2)))
          ((-((1 : ℝ) / 2)) * (1 - t) ^ (-((3 : ℝ) / 2))) (1 - t) := by
      convert hconst using 2
      rw [hexp]
    have hsub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
      (hasDerivAt_id t).const_sub 1
    have := hconst'.scomp t hsub
    convert this using 1
    simp only [f', neg_smul, one_smul]
    ring
  obtain ⟨ξ, hξI, hξeq⟩ :=
    exists_hasDerivAt_eq_slope f f' hspos hcont hderiv
  have hM : f s - f 0 = f' ξ * s := by
    have hlen : s - (0 : ℝ) = s := sub_zero s
    rw [hξeq, hlen]
    exact (div_mul_cancel₀ _ (ne_of_gt hspos)).symm
  have hf0 : f 0 = 1 := by simp only [f, sub_zero, Real.one_rpow]
  have hrew : (1 - s) ^ (-((1 : ℝ) / 2)) - 1 = ((1 : ℝ) / 2) * (1 - ξ) ^ (-((3 : ℝ) / 2)) * s := by
    simp only [f, f', hf0] at hM
    linarith
  have hξ1 : ξ ≤ 1 / 2 :=
    le_trans (le_of_lt hξI.2) (by simpa [s] using hs)
  have h1ξ : (1 : ℝ) / 2 ≤ 1 - ξ := by linarith
  have hpow : (1 - ξ) ^ (-((3 : ℝ) / 2)) ≤ ((1 : ℝ) / 2) ^ (-((3 : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_exponent_nonpos (by norm_num) h1ξ (by norm_num)
  have hhalf : ((1 : ℝ) / 2) ^ (-((3 : ℝ) / 2)) = (2 : ℝ) ^ ((3 : ℝ) / 2) := by
    have h2 : (0 : ℝ) < 2 := by norm_num
    have hx : ((1 : ℝ) / 2) ^ (-((3 : ℝ) / 2)) =
        (1 : ℝ) ^ (-((3 : ℝ) / 2)) / (2 : ℝ) ^ (-((3 : ℝ) / 2)) :=
      Real.div_rpow (by norm_num) (le_of_lt h2) _
    rw [hx, Real.one_rpow]
    have hne : (2 : ℝ) ^ (-((3 : ℝ) / 2)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h2 _)
    field_simp [hne]
    rw [← Real.rpow_add h2]
    norm_num
  have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    have : (2 : ℝ) ^ ((3 : ℝ) / 2) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      norm_num
    rw [this, Real.rpow_one, Real.sqrt_eq_rpow]
  have hcoef : ((1 : ℝ) / 2) * (1 - ξ) ^ (-((3 : ℝ) / 2)) ≤ Real.sqrt 2 := by
    have : ((1 : ℝ) / 2) * (1 - ξ) ^ (-((3 : ℝ) / 2)) ≤
        ((1 : ℝ) / 2) * ((1 : ℝ) / 2) ^ (-((3 : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hpow (by norm_num)
    rw [hhalf, h32] at this
    linarith
  have : Mweight ε υ - 1 = (1 - s) ^ (-((1 : ℝ) / 2)) - 1 := rfl
  rw [this, hrew]
  nlinarith [hcoef, hs0, sqrt_nonneg (2 : ℝ)]

theorem absN_eq_psi_div {υ : ℝ} (hυ : 1 < υ) :
    |Nfun υ| = psi υ / υ := by
  have hυ0 : 0 < υ := lt_trans zero_lt_one hυ
  rw [absN_eq_of_one_lt hυ]
  simp only [psi]
  have hsqrt : √υ = υ ^ ((1 : ℝ) / 2) := sqrt_eq_rpow υ
  rw [hsqrt]
  have : υ ^ (-((1 : ℝ) / 2)) = υ ^ ((1 : ℝ) / 2) / υ := by
    have : υ ^ ((1 : ℝ) / 2) / υ = υ ^ ((1 : ℝ) / 2) * υ ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg_one υ]
      field_simp
    rw [this, ← Real.rpow_add hυ0]
    ring_nf
  rw [this]
  field_simp [ne_of_gt hυ0]

/-! ## Integrability of `N` on `[1, b]` -/

theorem absN_le_sub_one_neg_third {υ : ℝ} (hυ : 1 < υ) (_hυ2 : υ ≤ 2) :
    |Nfun υ| ≤ (υ - 1) ^ (-(1 : ℝ) / 3) := by
  have hυ0 : 0 < υ := lt_trans zero_lt_one hυ
  rw [absN_eq_of_one_lt hυ]
  have hsqrt : υ ^ (-((1 : ℝ) / 2)) ≤ 1 := by
    have : υ ^ (-((1 : ℝ) / 2)) ≤ (1 : ℝ) ^ (-((1 : ℝ) / 2)) :=
      Real.rpow_le_rpow_of_exponent_nonpos (by norm_num : (0 : ℝ) < 1)
        (le_of_lt hυ) (by norm_num)
    simpa [Real.one_rpow] using this
  have hnn2 : 0 ≤ (υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)) := by
    have : υ ^ (-((1 : ℝ) / 3)) ≤ (υ - 1) ^ (-((1 : ℝ) / 3)) :=
      Real.rpow_le_rpow_of_exponent_nonpos (sub_pos.mpr hυ) (by linarith) (by norm_num)
    linarith
  have hmul :
      υ ^ (-((1 : ℝ) / 2)) *
          ((υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3))) ≤
        (υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)) := by
    have := mul_le_mul_of_nonneg_right hsqrt hnn2
    simpa using this
  have hdiff :
      (υ - 1) ^ (-((1 : ℝ) / 3)) - υ ^ (-((1 : ℝ) / 3)) ≤
        (υ - 1) ^ (-((1 : ℝ) / 3)) := by
    have : 0 ≤ υ ^ (-((1 : ℝ) / 3)) := (Real.rpow_pos_of_pos hυ0 _).le
    linarith
  have heq : (υ - 1) ^ (-((1 : ℝ) / 3)) = (υ - 1) ^ (-(1 : ℝ) / 3) := by
    congr 1
    ring
  rw [← heq]
  exact le_trans hmul hdiff

theorem intervalIntegrable_sub_one_neg_third {b : ℝ} (_hb : 1 ≤ b) :
    IntervalIntegrable (fun υ : ℝ => (υ - 1) ^ (-(1 : ℝ) / 3)) volume 1 b := by
  have h : IntervalIntegrable (fun u : ℝ => u ^ (-(1 : ℝ) / 3)) volume 0 (b - 1) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h' := h.comp_sub_right (1 : ℝ)
  have h1 : (0 : ℝ) + 1 = 1 := by ring
  have h2 : (b - 1) + 1 = b := by ring
  rwa [h1, h2] at h'

theorem cont_N_gt_one {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ContinuousOn Nfun (uIcc a b) := by
  rw [uIcc_of_le hab]
  unfold Nfun
  apply ContinuousOn.mul
  · exact ContinuousOn.rpow_const continuousOn_id fun υ hυ =>
      Or.inl (ne_of_gt (lt_of_lt_of_le (lt_trans zero_lt_one ha) hυ.1))
  · apply ContinuousOn.sub
    · exact ContinuousOn.rpow_const continuousOn_id fun υ hυ =>
        Or.inl (ne_of_gt (lt_of_lt_of_le (lt_trans zero_lt_one ha) hυ.1))
    · refine (continuous_abs.comp_continuousOn
          (continuousOn_id.sub continuousOn_const)).rpow_const ?_
      intro υ hυ
      exact Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le ha hυ.1))))

theorem intervalIntegrable_N_ge_two {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable Nfun volume a b := by
  have hc : ContinuousOn Nfun (uIcc a b) :=
    cont_N_gt_one (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ha) hab
  exact hc.intervalIntegrable

theorem cont_N_Ioo_one_two : ContinuousOn Nfun (Ioo (1 : ℝ) 2) := by
  unfold Nfun
  apply ContinuousOn.mul
  · exact ContinuousOn.rpow_const continuousOn_id fun υ hυ =>
      Or.inl (ne_of_gt (lt_trans zero_lt_one hυ.1))
  · apply ContinuousOn.sub
    · exact ContinuousOn.rpow_const continuousOn_id fun υ hυ =>
        Or.inl (ne_of_gt (lt_trans zero_lt_one hυ.1))
    · refine (continuous_abs.comp_continuousOn
          (continuousOn_id.sub continuousOn_const)).rpow_const ?_
      intro υ hυ
      exact Or.inl (abs_ne_zero.mpr (sub_ne_zero.mpr (ne_of_gt hυ.1)))

theorem intervalIntegrable_N_one_two :
    IntervalIntegrable Nfun volume 1 2 := by
  have hab : (1 : ℝ) ≤ 2 := by norm_num
  have hbound := intervalIntegrable_sub_one_neg_third hab
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hg : IntegrableOn (fun υ : ℝ => (υ - 1) ^ (-(1 : ℝ) / 3))
      (Ioc 1 2) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hbound
  have hmeas : AEStronglyMeasurable Nfun (volume.restrict (Ioc 1 2)) := by
    have hc := cont_N_Ioo_one_two.aestronglyMeasurable (μ := volume) measurableSet_Ioo
    have hμ : volume.restrict (Ioc (1 : ℝ) 2) =
        volume.restrict (Ioo (1 : ℝ) 2) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
    rwa [hμ]
  have hnorm : ∀ᵐ υ ∂volume.restrict (Ioc 1 2),
      ‖Nfun υ‖ ≤ (υ - 1) ^ (-(1 : ℝ) / 3) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun υ hυ => ?_
    have : |Nfun υ| ≤ (υ - 1) ^ (-(1 : ℝ) / 3) :=
      absN_le_sub_one_neg_third hυ.1 hυ.2
    simpa [Real.norm_eq_abs] using this
  exact hg.mono' hmeas hnorm

theorem one_sub_inv_succ {θ : ℝ} (hθ : -1 < θ) :
    1 - (1 + θ)⁻¹ = θ / (1 + θ) := by
  have hne : 1 + θ ≠ 0 := by linarith
  field_simp

theorem intervalIntegrable_N_from_one {b : ℝ} (hb : 1 ≤ b) :
    IntervalIntegrable Nfun volume 1 b := by
  rcases le_or_lt b 2 with h | h
  · exact intervalIntegrable_N_one_two.mono (by
      rw [uIcc_of_le hb, uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      exact Icc_subset_Icc le_rfl h) le_rfl
  · exact intervalIntegrable_N_one_two.trans
      (intervalIntegrable_N_ge_two (le_refl (2 : ℝ)) (le_of_lt h))

/-! ## Near-one remainder and substitution `∫₁^b N = ∫_{1/b}^1 tail` -/

theorem abs_integral_N_near_one {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    |∫ υ in (1 : ℝ)..(1 + θ), Nfun υ| ≤
      (3 / 2) * θ ^ ((2 : ℝ) / 3) + θ := by
  have hab : (1 : ℝ) ≤ 1 + θ := by linarith
  have hθ2 : 1 + θ ≤ 2 := by linarith
  have hf := intervalIntegrable_N_from_one hab
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 1 (1 + θ) :=
    intervalIntegrable_const
  have hbnd := (intervalIntegrable_sub_one_neg_third hab).add hconst
  have hmono :
      (∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ|) ≤
        ∫ υ in (1 : ℝ)..(1 + θ), (υ - 1) ^ (-(1 : ℝ) / 3) + 1 := by
    refine intervalIntegral.integral_mono_on hab hf.abs hbnd fun υ hυ => ?_
    rcases eq_or_lt_of_le hυ.1 with h1 | h1
    · subst h1
      have hN : |Nfun 1| = 1 := by
        have h1p : (1 : ℝ) ^ (-((1 : ℝ) / 2)) = 1 := Real.one_rpow _
        have h2p : (1 : ℝ) ^ (-((1 : ℝ) / 3)) = 1 := Real.one_rpow _
        have h0p : (0 : ℝ) ^ (-((1 : ℝ) / 3)) = 0 := Real.zero_rpow (by norm_num)
        simp only [Nfun, sub_self, abs_zero, h1p, h2p, h0p, sub_zero, mul_one, abs_one]
      have hr : ((1 : ℝ) - 1) ^ (-(1 : ℝ) / 3) = 0 := by
        simp [Real.zero_rpow (by norm_num : (-(1 : ℝ) / 3) ≠ 0)]
      linarith
    · have hle := absN_le_sub_one_neg_third h1 (le_trans hυ.2 hθ2)
      have : 0 ≤ (υ - 1) ^ (-(1 : ℝ) / 3) :=
        Real.rpow_nonneg (by linarith) _
      linarith [hle]
  have habs :
      |∫ υ in (1 : ℝ)..(1 + θ), Nfun υ| ≤ ∫ υ in (1 : ℝ)..(1 + θ), |Nfun υ| :=
    intervalIntegral.abs_integral_le_integral_abs hab
  have hsplit :
      (∫ υ in (1 : ℝ)..(1 + θ), (υ - 1) ^ (-(1 : ℝ) / 3) + 1) =
        (∫ υ in (1 : ℝ)..(1 + θ), (υ - 1) ^ (-(1 : ℝ) / 3)) +
          ∫ υ in (1 : ℝ)..(1 + θ), (1 : ℝ) :=
    intervalIntegral.integral_add (intervalIntegrable_sub_one_neg_third hab) hconst
  have hcomp :=
    intervalIntegral.integral_comp_sub_right (d := (1 : ℝ))
      (f := fun u : ℝ => u ^ (-(1 : ℝ) / 3)) (a := (1 : ℝ)) (b := 1 + θ)
  have hr := integral_rpow (r := -(1 : ℝ) / 3) (a := (0 : ℝ)) (b := θ)
    (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 3))
  have hz : (0 : ℝ) ^ (-(1 : ℝ) / 3 + 1) = 0 := by
    have : -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 := by ring
    rw [this, Real.zero_rpow (by norm_num)]
  have hden : -(1 : ℝ) / 3 + 1 = (2 : ℝ) / 3 := by ring
  have hinter : (∫ υ in (1 : ℝ)..(1 + θ), (υ - 1) ^ (-(1 : ℝ) / 3)) =
      (3 / 2) * θ ^ ((2 : ℝ) / 3) := by
    have h0 : (1 : ℝ) - 1 = 0 := by ring
    have h1 : (1 + θ) - 1 = θ := by ring
    rw [hcomp, h0, h1, hr, hz, hden]
    have hne : (2 : ℝ) ≠ 0 := by norm_num
    field_simp
    ring
  have hone : (∫ υ in (1 : ℝ)..(1 + θ), (1 : ℝ)) = θ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  linarith [habs, hmono, hsplit, hinter, hone]

theorem tail_nonpos {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w < 1) :
    tailIntegrand w ≤ 0 := by
  have h1w : 0 < 1 - w := by linarith
  have hpow : 0 ≤ w ^ (-(7 : ℝ) / 6) := by
    rcases eq_or_lt_of_le hw0 with h0 | h0
    · subst h0
      simp [Real.zero_rpow (by norm_num : (-(7 : ℝ) / 6) ≠ 0)]
    · exact (Real.rpow_pos_of_pos h0 _).le
  have hge : (1 : ℝ) ≤ (1 - w) ^ (-(1 : ℝ) / 3) := by
    have : (1 - w) ^ (-(1 : ℝ) / 3) ≥ (1 : ℝ) ^ (-(1 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_nonpos h1w (by linarith) (by norm_num)
    simpa [Real.one_rpow] using this
  have hg : gFun w ≤ 0 := by
    simp only [gFun]
    linarith
  simp only [tailIntegrand]
  exact mul_nonpos_of_nonneg_of_nonpos hpow hg

theorem abs_tail_ge_of_le_half {w : ℝ} (hw0 : 0 < w) (hw : w ≤ 1 / 2) :
    (1 / 3) * w ^ (-(1 : ℝ) / 6) ≤ |tailIntegrand w| := by
  have hw1 : w < 1 := by linarith
  have hinv : (2 : ℝ) ≤ w⁻¹ := by
    have := inv_anti₀ hw0 hw
    simpa using this
  have hN := absN_ge hinv
  have hcomp := N_comp_inv hw0 hw1
  have hsq : 0 < w ^ 2 := pow_pos hw0 2
  have habs : |tailIntegrand w| = |Nfun w⁻¹| * (w ^ 2)⁻¹ := by
    rw [← hcomp, abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg w))]
  have hpow : (w⁻¹) ^ (-((11 : ℝ) / 6)) * (w ^ 2)⁻¹ = w ^ (-(1 : ℝ) / 6) := by
    rw [Real.inv_rpow hw0.le, Real.rpow_neg hw0.le, inv_inv]
    have hsq' : (w ^ 2)⁻¹ = w ^ (-(2 : ℝ)) := by
      have : w ^ 2 = w ^ ((2 : ℕ) : ℝ) := (Real.rpow_natCast w 2).symm
      rw [this, Real.rpow_neg hw0.le]
      norm_num
    rw [hsq', ← Real.rpow_add hw0]
    ring_nf
  have : (1 / 3) * (w⁻¹) ^ (-((11 : ℝ) / 6)) * (w ^ 2)⁻¹ ≤
      |Nfun w⁻¹| * (w ^ 2)⁻¹ :=
    mul_le_mul_of_nonneg_right hN (inv_nonneg.mpr (sq_nonneg w))
  have hleft : (1 / 3) * (w⁻¹) ^ (-((11 : ℝ) / 6)) * (w ^ 2)⁻¹ =
      (1 / 3) * w ^ (-(1 : ℝ) / 6) := by
    calc
      (1 / 3) * (w⁻¹) ^ (-((11 : ℝ) / 6)) * (w ^ 2)⁻¹
          = (1 / 3) * ((w⁻¹) ^ (-((11 : ℝ) / 6)) * (w ^ 2)⁻¹) := by ring
      _ = (1 / 3) * w ^ (-(1 : ℝ) / 6) := by rw [hpow]
  rwa [habs, ← hleft]

set_option maxHeartbeats 800000 in
theorem integral_N_from_one_eq_tail {b : ℝ} (hb : (5 : ℝ) / 4 ≤ b) :
    (∫ υ in (1 : ℝ)..b, Nfun υ) =
      ∫ w in (b⁻¹)..1, tailIntegrand w := by
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have hb0 : 0 < b := by linarith
  have hzero :
      (∫ υ in (1 : ℝ)..b, Nfun υ) - ∫ w in (b⁻¹)..1, tailIntegrand w = 0 := by
    refine eq_zero_of_le_nat (C := (16 : ℝ)) (by norm_num) ?_
    intro n hn
    have hn0 : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 4) hn)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 4) hn)
    have hθ : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn0
    have hθ1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn1
    have hθ4 : (n : ℝ)⁻¹ ≤ 1 / 4 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have := inv_anti₀ (by norm_num : (0 : ℝ) < 4) this
      simpa using this
    have hθb : 1 + (n : ℝ)⁻¹ ≤ b := by linarith
    have hsubst := integral_N_subst hθ hθb
    have hN1 := intervalIntegrable_N_from_one (by linarith : (1 : ℝ) ≤ 1 + (n : ℝ)⁻¹)
    have hN2 : IntervalIntegrable Nfun volume (1 + (n : ℝ)⁻¹) b :=
      (cont_N_ge_one hθ hθb).intervalIntegrable
    have hNsplit := integral_add_adjacent_intervals hN1 hN2
    have hhi : b⁻¹ ≤ ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹ := inv_anti₀ (by linarith) hθb
    have hη : ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹ ≤ 1 := by
      exact inv_le_one_of_one_le₀ (by linarith)
    have ht1 := intervalIntegrable_tail_subset (inv_nonneg.mpr hb0.le) hη hhi
    have ht2 := intervalIntegrable_tail_subset
      (le_trans (inv_nonneg.mpr hb0.le) hhi) le_rfl hη
    have hTsplit := integral_add_adjacent_intervals ht1 ht2
    have hdiff :
        (∫ υ in (1 : ℝ)..b, Nfun υ) - ∫ w in (b⁻¹)..1, tailIntegrand w =
          (∫ υ in (1 : ℝ)..(1 + (n : ℝ)⁻¹), Nfun υ) -
            ∫ w in (((1 : ℝ) + (n : ℝ)⁻¹)⁻¹)..1, tailIntegrand w := by
      linarith [hNsplit, hTsplit, hsubst]
    have hNbd := abs_integral_N_near_one hθ (le_trans hθ4 (by norm_num))
    have hηval : 1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹ = (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹) :=
      one_sub_inv_succ (by linarith)
    have hηle : 1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹ ≤ (n : ℝ)⁻¹ := by
      have : 0 ≤ (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹) := by positivity
      have : (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹) ≤ (n : ℝ)⁻¹ := by
        have hden : 1 ≤ 1 + (n : ℝ)⁻¹ := by linarith
        exact div_le_self hθ.le hden
      linarith [hηval]
    have hηpos : 0 < 1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹ := by
      have : ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith)
      linarith
    have hη12 : 1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹ ≤ 1 / 2 :=
      le_trans hηle (le_trans hθ4 (by norm_num))
    have hTbd := Itail_right_remainder hηpos hη12
    have hlow :
        (1 : ℝ) - (1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹) =
          ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹ := by ring
    have hTbd' :
        |∫ w in (((1 : ℝ) + (n : ℝ)⁻¹)⁻¹)..1, tailIntegrand w| ≤
          4 * (n : ℝ)⁻¹ + 6 * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) := by
      have hpow : (1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹) ^ ((2 : ℝ) / 3) ≤
          ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow hηpos.le hηle (by norm_num)
      have hlin : 4 * (1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹) ≤ 4 * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left hηle (by norm_num)
      calc
        |∫ w in (((1 : ℝ) + (n : ℝ)⁻¹)⁻¹)..1, tailIntegrand w|
            ≤ 4 * (1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹) +
                6 * (1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹) ^ ((2 : ℝ) / 3) := by
              simpa [hlow] using hTbd
        _ ≤ 4 * (n : ℝ)⁻¹ +
                6 * (1 - ((1 : ℝ) + (n : ℝ)⁻¹)⁻¹) ^ ((2 : ℝ) / 3) := by
              linarith [hlin]
        _ ≤ 4 * (n : ℝ)⁻¹ + 6 * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) := by
              nlinarith [hpow, Real.rpow_nonneg hθ.le ((2 : ℝ) / 3)]
    have hsum :
        |(∫ υ in (1 : ℝ)..b, Nfun υ) - ∫ w in (b⁻¹)..1, tailIntegrand w| ≤
          (3 / 2) * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) + (n : ℝ)⁻¹ +
            4 * (n : ℝ)⁻¹ + 6 * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) := by
      rw [hdiff]
      have habs : ∀ x y : ℝ, |x - y| ≤ |x| + |y| := fun x y => by
        simpa using abs_add x (-y)
      convert (habs _ _).trans (add_le_add hNbd hTbd') using 1
      ring
    have hle :
        (3 / 2) * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) + (n : ℝ)⁻¹ +
            4 * (n : ℝ)⁻¹ + 6 * ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) ≤
          16 * (n : ℝ) ^ (-((2 : ℝ) / 3)) := by
      have hinv2 : ((n : ℝ)⁻¹) ^ ((2 : ℝ) / 3) = (n : ℝ) ^ (-((2 : ℝ) / 3)) := by
        rw [Real.inv_rpow (Nat.cast_nonneg n), Real.rpow_neg (Nat.cast_nonneg n)]
      have hinv1 : (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 : ℝ)) :=
        (Real.rpow_neg_one (n : ℝ)).symm
      have h1 : (n : ℝ) ^ (-(1 : ℝ)) ≤ (n : ℝ) ^ (-((2 : ℝ) / 3)) :=
        Real.rpow_le_rpow_of_exponent_le hn1
          (by norm_num : -(1 : ℝ) ≤ -((2 : ℝ) / 3))
      rw [hinv2, hinv1]
      nlinarith [h1, Real.rpow_nonneg (Nat.cast_nonneg n) (-((2 : ℝ) / 3))]
    exact le_trans hsum hle
  linarith [hzero]

theorem Tfun_ge {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    (2 / 5) * ε ^ ((5 : ℝ) / 6) ≤ ∫ w in (0 : ℝ)..ε, |tailIntegrand w| := by
  have hf := intervalIntegrable_tail_subset (by linarith) (by linarith) hε0.le
  have hr : IntervalIntegrable (fun w : ℝ => w ^ (-(1 : ℝ) / 6)) volume 0 ε :=
    (intervalIntegrable_rpow_neg_sixth.mono (by
      rw [uIcc_of_le hε0.le, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact Icc_subset_Icc le_rfl (by linarith : ε ≤ 1)) le_rfl)
  have hg := hr.const_mul ((1 : ℝ) / 3)
  have hmono :=
    intervalIntegral.integral_mono_on (hab := hε0.le) (hf := hg) (hg := hf.abs)
      (fun w hw => by
        rcases eq_or_lt_of_le hw.1 with h0 | h0
        · subst h0
          simp [tailIntegrand, Real.zero_rpow (by norm_num : (-(7 : ℝ) / 6) ≠ 0),
            Real.zero_rpow (by norm_num : (-(1 : ℝ) / 6) ≠ 0)]
        · exact abs_tail_ge_of_le_half h0 (le_trans hw.2 hε))
  have hmul :
      (∫ w in (0 : ℝ)..ε, (1 / 3) * w ^ (-(1 : ℝ) / 6)) =
        (1 / 3) * ∫ w in (0 : ℝ)..ε, w ^ (-(1 : ℝ) / 6) :=
    intervalIntegral.integral_const_mul _ _
  have hinter := integral_rpow_neg_sixth_zero hε0
  have : (1 / 3) * ((6 / 5) * ε ^ ((5 : ℝ) / 6)) =
      (2 / 5) * ε ^ ((5 : ℝ) / 6) := by ring
  linarith [hmono, hmul, hinter, this]

theorem integral_N_to_inv_eps {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 5) :
    (∫ υ in (0 : ℝ)..(1 / ε), Nfun υ) =
      Beta + ∫ w in (0 : ℝ)..ε, |tailIntegrand w| := by
  have hε1 : ε ≤ 1 / 2 := le_trans hε (by norm_num)
  have h1ε : (5 : ℝ) ≤ 1 / ε :=
    (le_div_iff₀ hε0).mpr (by linarith)
  have hb : (5 : ℝ) / 4 ≤ 1 / ε := by linarith
  have h01 : IntervalIntegrable Nfun volume 0 1 := intervalIntegrable_N_unit
  have h1b : IntervalIntegrable Nfun volume 1 (1 / ε) :=
    intervalIntegrable_N_from_one (by linarith)
  have hNsplit := integral_add_adjacent_intervals h01 h1b
  have htail := integral_N_from_one_eq_tail hb
  have h0ε := intervalIntegrable_tail_subset (by linarith) (by linarith) hε0.le
  have hε1t := intervalIntegrable_tail_subset hε0.le le_rfl
    (le_trans hε (by norm_num : (1 : ℝ) / 5 ≤ 1))
  have hTsplit := integral_add_adjacent_intervals h0ε hε1t
  have hItail : (∫ w in (0 : ℝ)..1, tailIntegrand w) = Itail := rfl
  have hunit := integral_N_unit
  have hIeq := Itail_eq_two_Beta_sub_six
  have hneg : (∫ w in (0 : ℝ)..ε, tailIntegrand w) =
      -∫ w in (0 : ℝ)..ε, |tailIntegrand w| := by
    have hεlt : ε < 1 := by linarith
    have hcongr : ∀ w ∈ uIcc (0 : ℝ) ε, tailIntegrand w = -|tailIntegrand w| := by
      intro w hw
      rw [uIcc_of_le hε0.le] at hw
      have : tailIntegrand w ≤ 0 :=
        tail_nonpos hw.1 (lt_of_le_of_lt hw.2 hεlt)
      rw [abs_of_nonpos this, neg_neg]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg]
  have hflip : (∫ w in ε..1, tailIntegrand w) =
      (∫ w in (0 : ℝ)..1, tailIntegrand w) - ∫ w in (0 : ℝ)..ε, tailIntegrand w := by
    linarith [hTsplit]
  have : (∫ υ in (0 : ℝ)..(1 / ε), Nfun υ) =
      (6 - Beta) + (Itail - ∫ w in (0 : ℝ)..ε, tailIntegrand w) := by
    have h1εinv : (1 / ε)⁻¹ = ε := by field_simp
    have hfrom : (∫ υ in (1 : ℝ)..(1 / ε), Nfun υ) =
        ∫ w in ε..1, tailIntegrand w := by
      simpa [h1εinv] using htail
    linarith [hNsplit, hunit, hfrom, hflip, hItail]
  linarith [this, hIeq, hneg]

end LeanEhpD3.DeltaPrimeM

