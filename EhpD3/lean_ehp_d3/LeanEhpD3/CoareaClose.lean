import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaCardano
import LeanEhpD3.CoareaChart2
import LeanEhpD3.CoareaFiber
import LeanEhpD3.CoareaGof
import LeanEhpD3.CoareaHead
import LeanEhpD3.CoareaJac
import LeanEhpD3.CoareaJacSub
import LeanEhpD3.CoareaMaj
import LeanEhpD3.Geometric
import LeanEhpD3.LambdaQuad
import LeanEhpD3.TheoremZ
import LeanEhpD3.WeightMono
import LeanEhpD3.ZoneBound

/-!
# Closing comparison `ell ≤ ellBound`
-/

namespace LeanEhpD3.CoareaClose

open Real Set MeasureTheory intervalIntegral
open scoped Interval
open LeanEhpD3.Coarea LeanEhpD3.CoareaChart2 LeanEhpD3.CoareaFiber
open LeanEhpD3.CoareaGof LeanEhpD3.CoareaHead
open LeanEhpD3.CoareaJac LeanEhpD3.CoareaJacSub LeanEhpD3.CoareaMaj
open LeanEhpD3.Geometric LeanEhpD3.LambdaQuad LeanEhpD3.TheoremZ
open LeanEhpD3.ZoneBound

theorem dint_le_Phi_chart {p : RealNorm} {φ : ℝ} (hpκ : 0 < p.κ)
    (hPi : PiC p φ ≠ 0) :
    dint p φ ≤
      (1 / 3) * p.κ ^ (-((2 : ℝ) / 3)) * Phi (zChart p φ) := by
  have h := dint_le_Phi hpκ hPi
  rwa [zOf_eq_zChart hpκ hPi] at h

theorem fiber_diff_of_pos {p : RealNorm} {φ : ℝ} (hPi : 0 < PiAbs p φ) :
    fiberSum (cardanoPoly p) φ - gint p φ = dint p φ := by
  have := fiberSum_split hPi
  linarith

theorem kappa_pow_id {κ : ℝ} (hκ : 0 < κ) :
    κ ^ (-((2 : ℝ) / 3)) * κ = κ ^ ((1 : ℝ) / 3) := by
  calc
    κ ^ (-((2 : ℝ) / 3)) * κ
        = κ ^ (-((2 : ℝ) / 3)) * κ ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = κ ^ (-((2 : ℝ) / 3) + 1) := (Real.rpow_add hκ _ _).symm
    _ = κ ^ ((1 : ℝ) / 3) := by norm_num

theorem Dchart_from_Phi_integral {κ I : ℝ} (hκ : 0 < κ) :
    (1 / 3) * κ ^ (-((2 : ℝ) / 3)) * (2 * κ * I) = Dchart κ I := by
  have hpow := kappa_pow_id hκ
  have : (1 / 3) * κ ^ (-((2 : ℝ) / 3)) * (2 * κ) =
      (2 / 3) * κ ^ ((1 : ℝ) / 3) := by
    calc
      (1 / 3) * κ ^ (-((2 : ℝ) / 3)) * (2 * κ)
          = (2 / 3) * (κ ^ (-((2 : ℝ) / 3)) * κ) := by ring
      _ = (2 / 3) * κ ^ ((1 : ℝ) / 3) := by rw [hpow]
  rw [← mul_assoc, this]
  simp only [Dchart]
  ring

theorem ell_le_bound_of_Dint {p : RealNorm} (hpκ : 0 < p.κ)
    (hεw : p.ε ≤ 1 / 5)
    (hD : Dint p ≤ D p (p.eps_pos_of_kappa_pos hpκ)) :
    ell p ≤ ellBound p (p.eps_pos_of_kappa_pos hpκ) := by
  have hε : 0 < p.ε := p.eps_pos_of_kappa_pos hpκ
  have hG : Gint p = Gof p.ε := Gint_eq_Gof hpκ hεw
  have hsplit := ell_eq_Gint_add_Dint p
  have : ell p = Gof p.ε + Dint p := by rw [hsplit, hG]
  rw [this]
  simp only [ellBound]
  exact add_le_add_left hD (Gof p.ε)

theorem intervalIntegrable_gint (p : RealNorm) (hpκ : 0 < p.κ)
    (hεw : p.ε ≤ 1 / 5) :
    IntervalIntegrable (gint p) volume 0 (2 * Real.pi) := by
  have hε := p.eps_pos_of_kappa_pos hpκ
  have h0 := intervalIntegrable_gintOf_zero_pi hε hεw
  have h1 : IntervalIntegrable (gintOf p.ε) volume Real.pi (2 * Real.pi) := by
    have hcomp := h0.comp_sub_left (2 * Real.pi)
    have e0 : 2 * Real.pi - Real.pi = Real.pi := by ring
    have e1 : 2 * Real.pi - 0 = 2 * Real.pi := by ring
    rw [e0, e1] at hcomp
    refine hcomp.symm.congr ?_
    refine ae_restrict_of_forall_mem measurableSet_uIoc ?_
    intro φ _; exact gintOf_reflect p.ε φ
  have : gint p = gintOf p.ε := funext (gint_eq_gintOf p)
  rw [this]
  exact h0.trans h1

theorem PiC_eq_zero_iff (p : RealNorm) (φ : ℝ) :
    PiC p φ = 0 ↔ Real.cos φ = -p.β₀ := by
  have hlam : lam φ ≠ 0 := lam_ne_zero φ
  have h := PiC_eq_cos p φ
  have hcast : (2 * (Real.cos φ + p.β₀) : ℂ) =
      ((2 * (Real.cos φ + p.β₀) : ℝ) : ℂ) := by
    simp [Complex.ofReal_mul, Complex.ofReal_add]
  constructor
  · intro h0
    have hmul : ((2 * (Real.cos φ + p.β₀) : ℂ) * lam φ) = 0 := by
      rw [← h, h0]
    have h2 : (2 * (Real.cos φ + p.β₀) : ℂ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_right hlam
    have hR : (2 * (Real.cos φ + p.β₀) : ℝ) = 0 := by
      rw [hcast] at h2
      exact Complex.ofReal_eq_zero.mp h2
    nlinarith
  · intro hc
    have hR : (2 * (Real.cos φ + p.β₀) : ℝ) = 0 := by linarith
    have hC : (2 * (Real.cos φ + p.β₀) : ℂ) = 0 := by
      rw [hcast, hR, Complex.ofReal_zero]
    rw [h, hC, zero_mul]

theorem countable_cos_eq (c : ℝ) :
    Set.Countable {φ : ℝ | Real.cos φ = c} := by
  by_cases hc : |c| ≤ 1
  · let α := Real.arccos c
    have hα : Real.cos α = c :=
      Real.cos_arccos (neg_le_of_abs_le hc) (le_of_abs_le hc)
    have hsub :
        {φ : ℝ | Real.cos φ = c} ⊆
          (Set.range fun k : ℤ => α + 2 * Real.pi * k) ∪
            Set.range fun k : ℤ => -α + 2 * Real.pi * k := by
      intro φ hφ
      have hex : ∃ k : ℤ,
          α = 2 * k * Real.pi + φ ∨ α = 2 * k * Real.pi - φ :=
        (Real.cos_eq_cos_iff (x := φ) (y := α)).mp (hφ.trans hα.symm)
      obtain ⟨k, hk | hk⟩ := hex
      · refine Or.inl ⟨-k, ?_⟩
        change α + 2 * Real.pi * ((-k : ℤ) : ℝ) = φ
        have hφeq : φ = α - 2 * (k : ℝ) * Real.pi := by linarith [hk]
        rw [Int.cast_neg, hφeq]
        ring
      · refine Or.inr ⟨k, ?_⟩
        change -α + 2 * Real.pi * (k : ℝ) = φ
        have hφeq : φ = 2 * (k : ℝ) * Real.pi - α := by linarith [hk]
        rw [hφeq]
        ring
    exact ((Set.countable_range _).union (Set.countable_range _)).mono hsub
  · have : {φ : ℝ | Real.cos φ = c} = ∅ := by
      ext φ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hc (h ▸ Real.abs_cos_le_one φ)
    simp [this]

theorem PiC_ne_zero_ae (p : RealNorm) : ∀ᵐ φ : ℝ, PiC p φ ≠ 0 := by
  rw [ae_iff]
  have : {φ : ℝ | ¬ PiC p φ ≠ 0} = {φ : ℝ | Real.cos φ = -p.β₀} := by
    ext φ
    simp [PiC_eq_zero_iff]
  rw [this]
  exact (countable_cos_eq (-p.β₀)).measure_zero volume

theorem what_nonneg (p : RealNorm) {z : ℝ}
    (hz0 : 0 ≤ z) (hz : z ≤ (3 : ℝ) / 4) :
    0 ≤ WeightMono.what p.β₀ z := by
  have hP := Pplus_pos_icc p.beta0_nonneg p.beta0_le_one hz0 hz
  have hM := Pminus_pos_icc p.beta0_nonneg p.beta0_le_one hz0 hz
  simp only [WeightMono.what]
  have h1 : 0 ≤ (WeightMono.Pplus p.β₀ z) ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_nonneg (le_of_lt hP) _
  have h2 : 0 ≤ (WeightMono.Pminus p.β₀ z) ^ (-((1 : ℝ) / 2)) :=
    Real.rpow_nonneg (le_of_lt hM) _
  linarith

theorem Iover_nonneg (p : RealNorm) (hε : 0 < p.ε) : 0 ≤ Iover p hε := by
  have hA : 0 ≤ IA p := by
    have hle : (0 : ℝ) ≤ (3 : ℝ) / 4 := by norm_num
    have hnn : ∀ z ∈ Icc (0 : ℝ) (3 / 4),
        0 ≤ PhiA z * WeightMono.what p.β₀ z :=
      fun z hz => mul_nonneg (PhiA_nonneg hz.1 hz.2) (what_nonneg p hz.1 hz.2)
    have := intervalIntegral.integral_nonneg (μ := volume) hle hnn
    simp only [IA]
    linarith
  have hBp : 0 ≤ IBplus p hε := by
    have hle : (3 : ℝ) / 4 ≤ p.zPlus hε := le_of_lt p.zPlus_gt_three_quarters
    refine intervalIntegral.integral_nonneg (μ := volume) hle ?_
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hz.1
    rcases eq_or_lt_of_le hz.2 with h | h
    · have hzp : intgPlus p hε z = 0 := by
        simp only [intgPlus]
        rw [h, sub_self, Real.zero_rpow (by norm_num), mul_zero]
      simp only [ibPlus, hzp, mul_zero]; exact le_rfl
    · exact mul_nonneg (mul_nonneg (PhiB_nonneg hz0) hz0.le)
        (intgPlus_nonneg p hε hz0 h)
  have hBm : 0 ≤ IBminus p := by
    have hle : (3 : ℝ) / 4 ≤ p.zMinus := le_of_lt p.zMinus_gt_three_quarters
    refine intervalIntegral.integral_nonneg (μ := volume) hle ?_
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3 / 4) hz.1
    rcases eq_or_lt_of_le hz.2 with h | h
    · have hzm : intgMinus p z = 0 := by
        simp only [intgMinus]
        rw [h, sub_self, Real.zero_rpow (by norm_num), mul_zero]
      simp only [ibMinus, hzm, mul_zero]; exact le_rfl
    · exact mul_nonneg (mul_nonneg (PhiB_nonneg hz0) hz0.le)
        (intgMinus_nonneg p hz0 h)
  simp only [Iover]
  linarith [hA, hBp, hBm]

theorem Dchart_nonneg {p : RealNorm} (hpκ : 0 < p.κ) (hε : 0 < p.ε) :
    0 ≤ D p hε := by
  simp only [D, Dchart]
  have hI := Iover_nonneg p hε
  have hpow : 0 ≤ p.κ ^ ((1 : ℝ) / 3) := (Real.rpow_pos_of_pos hpκ _).le
  have h23 : 0 ≤ (2 / 3 : ℝ) := by norm_num
  exact mul_nonneg (mul_nonneg h23 hI) hpow

theorem Gint_nonneg (p : RealNorm) : 0 ≤ Gint p := by
  refine intervalIntegral.integral_nonneg (μ := volume) (by positivity) ?_
  intro φ _
  exact Real.rpow_nonneg (PiAbs_nonneg p φ) _

theorem fiber_diff_le_Phi_ae {p : RealNorm} (hpκ : 0 < p.κ) :
    (fun φ => fiberSum (cardanoPoly p) φ - gint p φ)
      ≤ᵐ[volume]
      fun φ => (1 / 3) * p.κ ^ (-((2 : ℝ) / 3)) * Phi (zChart p φ) := by
  filter_upwards [PiC_ne_zero_ae p] with φ hPi
  have hdiff := fiber_diff_of_pos (PiAbs_pos_of_PiC hPi)
  rw [hdiff]
  exact dint_le_Phi_chart hpκ hPi

theorem Dint_le_Dchart {p : RealNorm} (hpκ : 0 < p.κ) (hεw : p.ε ≤ 1 / 5) :
    Dint p ≤ D p (p.eps_pos_of_kappa_pos hpκ) := by
  have hε := p.eps_pos_of_kappa_pos hpκ
  have hGint := intervalIntegrable_gint p hpκ hεw
  have hGeq : Gint p = Gof p.ε := Gint_eq_Gof hpκ hεw
  by_cases hF : IntervalIntegrable (fiberSum (cardanoPoly p))
      volume 0 (2 * Real.pi)
  · have hdiff := hF.sub hGint
    have hsub :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            fiberSum (cardanoPoly p) φ - gint p φ) =
          ell p - Gint p := by
      have hell : ell p =
          ∫ φ in (0 : ℝ)..(2 * Real.pi), fiberSum (cardanoPoly p) φ := rfl
      have hG : Gint p = ∫ φ in (0 : ℝ)..(2 * Real.pi), gint p φ := rfl
      rw [hell, hG, intervalIntegral.integral_sub hF hGint]
    have hCΦ : IntervalIntegrable
        (fun φ => (1 / 3) * p.κ ^ (-((2 : ℝ) / 3)) * Phi (zChart p φ))
        volume 0 (2 * Real.pi) :=
      (intervalIntegrable_Phi_zChart p hpκ hε).const_mul _
    have hle := fiber_diff_le_Phi_ae (p := p) hpκ
    have hmono :=
      intervalIntegral.integral_mono_ae (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        hdiff hCΦ hle
    have hCint :
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (1 / 3) * p.κ ^ (-((2 : ℝ) / 3)) * Phi (zChart p φ)) =
          (1 / 3) * p.κ ^ (-((2 : ℝ) / 3)) *
            ∫ φ in (0 : ℝ)..(2 * Real.pi), Phi (zChart p φ) :=
      intervalIntegral.integral_const_mul _ _
    have hΦ := integral_Phi_dphi_eq_2kappa_Iover hpκ hεw
    have hD := Dchart_from_Phi_integral (I := Iover p hε) hpκ
    simp only [Dint, D]
    calc
      ell p - Gint p
          = ∫ φ in (0 : ℝ)..(2 * Real.pi),
              fiberSum (cardanoPoly p) φ - gint p φ := hsub.symm
      _ ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (1 / 3) * p.κ ^ (-((2 : ℝ) / 3)) * Phi (zChart p φ) := hmono
      _ = (1 / 3) * p.κ ^ (-((2 : ℝ) / 3)) * (2 * p.κ * Iover p hε) := by
          rw [hCint, hΦ]
      _ = Dchart p.κ (Iover p hε) := hD
  · have hell : ell p = 0 := by
      simp only [ell, ellCoarea, ellCurve]
      exact intervalIntegral.integral_undef hF
    have hGnn : 0 ≤ Gint p := Gint_nonneg p
    have hDnn := Dchart_nonneg hpκ hε
    simp only [Dint, hell, hGeq]
    linarith

theorem coarea_le_bound (p : RealNorm) (hpκ : 0 < p.κ) (hε : p.ε ≤ 1 / 5) :
    ell p ≤ ellBound p (p.eps_pos_of_kappa_pos hpκ) :=
  ell_le_bound_of_Dint hpκ hε (Dint_le_Dchart hpκ hε)

end LeanEhpD3.CoareaClose
