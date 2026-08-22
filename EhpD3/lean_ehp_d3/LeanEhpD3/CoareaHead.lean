import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Head identification `Gint = Gof` (Lemma 2 + Theorem Δ)

`x = (1+cos φ)/2` converts `∫ |Pi|^{-1/3}` into `2^{1/3} Υ(ε)`.
`x = ε υ` identifies `Υ(0) − Υ(ε) = ε^{1/6} M(ε)`.
-/

namespace LeanEhpD3.CoareaHead

open Real Set MeasureTheory intervalIntegral
open LeanEhpD3.Coarea LeanEhpD3.Geometric LeanEhpD3.TheoremZ
open LeanEhpD3.DeltaPrime LeanEhpD3.DeltaRoute1

/-! ## The `x`-chart -/

noncomputable def xChart (φ : ℝ) : ℝ := (1 + Real.cos φ) / 2

theorem xChart_one_sub (φ : ℝ) : 1 - xChart φ = (1 - Real.cos φ) / 2 := by
  simp only [xChart]; ring

theorem xChart_mul_one_sub (φ : ℝ) :
    xChart φ * (1 - xChart φ) = Real.sin φ ^ 2 / 4 := by
  rw [xChart_one_sub]
  simp only [xChart]
  have h : (1 + Real.cos φ) / 2 * ((1 - Real.cos φ) / 2) =
      (1 - Real.cos φ ^ 2) / 4 := by ring
  rw [h, ← Real.sin_sq_add_cos_sq φ]
  ring

theorem hasDerivAt_xChart (φ : ℝ) :
    HasDerivAt xChart (-Real.sin φ / 2) φ := by
  have hc : HasDerivAt Real.cos (-Real.sin φ) φ := Real.hasDerivAt_cos φ
  have h1 : HasDerivAt (fun t : ℝ => (1 : ℝ) + Real.cos t) (-Real.sin φ) φ := by
    simpa using (hasDerivAt_const φ (1 : ℝ)).add hc
  simpa [xChart] using h1.div_const 2

theorem continuous_xChart : Continuous xChart := by
  unfold xChart
  continuity

theorem xChart_zero : xChart 0 = 1 := by simp [xChart]

theorem xChart_pi : xChart Real.pi = 0 := by simp [xChart]

theorem xChart_two_pi : xChart (2 * Real.pi) = 1 := by
  simp only [xChart]
  rw [Real.cos_two_pi]
  norm_num

noncomputable def phiStar (ε : ℝ) : ℝ := Real.arccos (2 * ε - 1)

theorem cos_phiStar {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.cos (phiStar ε) = 2 * ε - 1 := by
  exact Real.cos_arccos (by linarith) (by linarith)

theorem xChart_phiStar {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    xChart (phiStar ε) = ε := by
  simp only [xChart, cos_phiStar hε0 hε1]; ring

theorem phiStar_mem {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    phiStar ε ∈ Ioo 0 Real.pi := by
  have hpos : 0 < phiStar ε := (Real.arccos_pos).2 (by linarith)
  have hltπ : phiStar ε < Real.pi := by
    have hle := Real.arccos_le_pi (2 * ε - 1)
    have hne : phiStar ε ≠ Real.pi := by
      intro h
      have := Real.arccos_eq_pi.mp h
      linarith
    exact lt_of_le_of_ne hle hne
  exact ⟨hpos, hltπ⟩

theorem sqrt_four : √(4 : ℝ) = 2 := by
  have h : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]

theorem sin_eq_two_sqrt {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) :
    Real.sin φ = 2 * √(xChart φ * (1 - xChart φ)) := by
  have hprod := xChart_mul_one_sub φ
  have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hπ
  have hsq : 0 ≤ Real.sin φ ^ 2 := sq_nonneg _
  have hsqrt : √(xChart φ * (1 - xChart φ)) = |Real.sin φ| / 2 := by
    rw [hprod, Real.sqrt_div hsq (4 : ℝ), Real.sqrt_sq_eq_abs, sqrt_four]
  rw [hsqrt, abs_of_nonneg hs]
  ring

theorem xChart_deriv_eq {φ : ℝ} (h0 : 0 ≤ φ) (hπ : φ ≤ Real.pi) :
    -Real.sin φ / 2 = -√(xChart φ * (1 - xChart φ)) := by
  rw [sin_eq_two_sqrt h0 hπ]
  ring

/-! ## Head as a function of `ε` -/

noncomputable def gintOf (ε φ : ℝ) : ℝ :=
  (4 * |(1 + Real.cos φ) / 2 - ε|) ^ (-((1 : ℝ) / 3))

theorem gint_eq_gintOf (p : RealNorm) (φ : ℝ) :
    gint p φ = gintOf p.ε φ := by
  simp only [gint, gintOf, PiAbs_eq_four_x]

theorem Gint_eq_integral_gintOf (p : RealNorm) :
    Gint p = ∫ φ in (0 : ℝ)..(2 * Real.pi), gintOf p.ε φ := by
  simp only [Gint]
  refine intervalIntegral.integral_congr ?_
  intro φ _
  exact gint_eq_gintOf p φ

noncomputable def xDens (ε x : ℝ) : ℝ :=
  (4 * |x - ε|) ^ (-((1 : ℝ) / 3)) * (x * (1 - x)) ^ (-((1 : ℝ) / 2))

theorem xDens_eq_four (ε x : ℝ) :
    xDens ε x = (4 : ℝ) ^ (-((1 : ℝ) / 3)) * upsilonIntegrand ε x := by
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  have habs : (0 : ℝ) ≤ |x - ε| := abs_nonneg _
  simp only [xDens, upsilonIntegrand]
  rw [mul_rpow h4 habs]
  ring

theorem gintOf_eq_xChart (ε φ : ℝ) :
    gintOf ε φ = (4 * |xChart φ - ε|) ^ (-((1 : ℝ) / 3)) :=
  rfl

/-! ## `x = ε υ` kernel identity (Theorem Δ) -/

theorem rpow_eps_pref {ε : ℝ} (hε : 0 < ε) :
    ε * ε ^ (-((1 : ℝ) / 3)) * ε ^ (-((1 : ℝ) / 2)) = ε ^ ((1 : ℝ) / 6) := by
  calc ε * ε ^ (-((1 : ℝ) / 3)) * ε ^ (-((1 : ℝ) / 2))
      = ε ^ (1 : ℝ) * ε ^ (-((1 : ℝ) / 3)) * ε ^ (-((1 : ℝ) / 2)) := by
        rw [Real.rpow_one]
    _ = ε ^ ((1 : ℝ) + -((1 : ℝ) / 3)) * ε ^ (-((1 : ℝ) / 2)) := by
        rw [← Real.rpow_add hε]
    _ = ε ^ (((1 : ℝ) + -((1 : ℝ) / 3)) + -((1 : ℝ) / 2)) := by
        rw [← Real.rpow_add hε]
    _ = ε ^ ((1 : ℝ) / 6) := by norm_num

theorem kernel_subst {ε υ : ℝ} (hε : 0 < ε) (hυ0 : 0 < υ) (hυ1 : ε * υ < 1) :
    upsilonIntegrand 0 (ε * υ) * ε - upsilonIntegrand ε (ε * υ) * ε =
      ε ^ ((1 : ℝ) / 6) * Nfun υ * Mweight ε υ := by
  have hευ : 0 < ε * υ := mul_pos hε hυ0
  have h1 : 0 < 1 - ε * υ := by linarith
  have habs0 : |ε * υ - 0| = ε * υ := by rw [sub_zero, abs_of_pos hευ]
  have habs1 : |ε * υ - ε| = ε * |υ - 1| := by
    have : ε * υ - ε = ε * (υ - 1) := by ring
    rw [this, abs_mul, abs_of_pos hε]
  have hprod : ((ε * υ) * (1 - ε * υ)) ^ (-((1 : ℝ) / 2)) =
      (ε * υ) ^ (-((1 : ℝ) / 2)) * (1 - ε * υ) ^ (-((1 : ℝ) / 2)) :=
    mul_rpow (le_of_lt hευ) (le_of_lt h1)
  have hx0 : (ε * υ) ^ (-((1 : ℝ) / 3)) =
      ε ^ (-((1 : ℝ) / 3)) * υ ^ (-((1 : ℝ) / 3)) :=
    mul_rpow (le_of_lt hε) (le_of_lt hυ0)
  have hx1 : (ε * υ) ^ (-((1 : ℝ) / 2)) =
      ε ^ (-((1 : ℝ) / 2)) * υ ^ (-((1 : ℝ) / 2)) :=
    mul_rpow (le_of_lt hε) (le_of_lt hυ0)
  have hx2 : (ε * |υ - 1|) ^ (-((1 : ℝ) / 3)) =
      ε ^ (-((1 : ℝ) / 3)) * |υ - 1| ^ (-((1 : ℝ) / 3)) :=
    mul_rpow (le_of_lt hε) (abs_nonneg _)
  have hpref := rpow_eps_pref hε
  simp only [upsilonIntegrand, Nfun, Mweight, habs0, habs1, hprod, hx0, hx1, hx2]
  rw [← hpref]
  ring

end LeanEhpD3.CoareaHead
