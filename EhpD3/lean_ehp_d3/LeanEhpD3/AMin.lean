import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import LeanEhpD3.Constants
import LeanEhpD3.V3
import LeanEhpD3.Bounds

/-!
# Exact minimum `a_min` (Part VII §3.1)

* If `σ ≥ 1/4`: `a_min = 2g` (AM–GM), and `a_min > 1` for `g ≥ 4^{-1/3}`.
* If `σ ≤ 1/4`: `a_min = (1-q)^{2/3} + q^{2/3}` with `q(1-q)=σ`;
  lower bound via `ℓ(g) = ρ + g²/ρ`, `ρ = (1-2g³)^{2/3}`.
-/

namespace LeanEhpD3.AMin

open Real LeanEhpD3.V3 LeanEhpD3.Constants LeanEhpD3.TheoremDBounds

/-- Auxiliary `ρ = (1 - 2g³)^{2/3}` used for `σ ≤ 1/4`. -/
noncomputable def rho (g : ℝ) : ℝ := (1 - 2 * g ^ 3) ^ ((2 : ℝ) / 3)

/-- `ℓ(g) = ρ + g²/ρ`. -/
noncomputable def ell (g : ℝ) : ℝ :=
  rho g + g ^ 2 / rho g

/-- On the AM–GM zone, `a_min = 2g > 1`. -/
theorem a_min_gt_one_AMGM {g : ℝ}
    (hg : (4 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g) :
    (1 : ℝ) < 2 * g :=
  two_g_gt_one_of_ge_four_cbrt hg

/-- For `0 < g ≤ 3/4`, the cubic comparison `(4/3)g³ ≤ g²` holds. -/
theorem four_thirds_bound {g : ℝ} (hg0 : 0 < g) (hg : g ≤ (3 : ℝ) / 4) :
    (4 : ℝ) / 3 * g ^ 3 ≤ g ^ 2 :=
  four_thirds_g_cube_le_g_sq hg0 hg

/-- V3 domain sits inside `(0, 3/4]`. -/
theorem V3_domain_le_three_quarters {g : ℝ}
    (hg : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    g ≤ (3 : ℝ) / 4 :=
  le_trans hg (le_of_lt three_neg_third_lt_three_quarters)

/-- Target algebraic step for `ℓ ≥ 1`: `g² ≥ (4/3)g³` on the V3 domain. -/
theorem g_sq_ge_four_thirds_cube {g : ℝ} (hg0 : 0 < g)
    (hg : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    (4 : ℝ) / 3 * g ^ 3 ≤ g ^ 2 :=
  four_thirds_bound hg0 (V3_domain_le_three_quarters hg)

/-- Polynomial identity: `2(1-t³) - 3t²(1-t²) = (t-1)²(3t²+4t+2)`. -/
theorem amin_poly_id (t : ℝ) :
    2 * (1 - t ^ 3) - 3 * t ^ 2 * (1 - t ^ 2)
      = (t - 1) ^ 2 * (3 * t ^ 2 + 4 * t + 2) := by
  ring

/-- Hence `3 t²(1-t²) ≤ 2(1-t³)` for all real `t`. -/
theorem amin_poly_nonneg (t : ℝ) :
    3 * t ^ 2 * (1 - t ^ 2) ≤ 2 * (1 - t ^ 3) := by
  have hid := amin_poly_id t
  have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg _
  have hquad : 0 ≤ 3 * t ^ 2 + 4 * t + 2 := by
    nlinarith [sq_nonneg (t + 2 / 3)]
  have : 0 ≤ (t - 1) ^ 2 * (3 * t ^ 2 + 4 * t + 2) := mul_nonneg hsq hquad
  linarith [hid]

/-- With `t = (1-x)^{1/3}`, `x = 1-t³`, `ρ = t²`: `ρ(1-ρ) ≤ (2/3)x`. -/
theorem rho_one_sub_le {t x ρ : ℝ}
    (_ht : 0 ≤ t) (hx : x = 1 - t ^ 3) (hρ : ρ = t ^ 2) :
    ρ * (1 - ρ) ≤ (2 / 3) * x := by
  have := amin_poly_nonneg t
  have h3 : 3 * ρ * (1 - ρ) ≤ 2 * x := by
    rw [hρ, hx]
    simpa [pow_two] using this
  have hpos : (0 : ℝ) < 3 := by norm_num
  have := (div_le_div_iff_of_pos_right hpos).mpr h3
  convert this using 1 <;> ring

/-- If `0 < ρ` and `ρ(1-ρ) ≤ g²` then `ℓ = ρ + g²/ρ ≥ 1`. -/
theorem ell_ge_one_of {g ρ : ℝ} (hρ : 0 < ρ)
    (h : ρ * (1 - ρ) ≤ g ^ 2) :
    (1 : ℝ) ≤ ρ + g ^ 2 / ρ := by
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  have : 0 ≤ ρ ^ 2 - ρ + g ^ 2 := by nlinarith [h]
  have : 0 ≤ (ρ ^ 2 - ρ + g ^ 2) / ρ :=
    div_nonneg this (le_of_lt hρ)
  have hid : ρ + g ^ 2 / ρ - 1 = (ρ ^ 2 - ρ + g ^ 2) / ρ := by
    field_simp [hρ0]
    ring
  linarith

/-- On `σ ≤ 1/4` we have `x = 2g³ ≤ 1/2 < 1`, so `ρ > 0` and `ell g ≥ 1`. -/
theorem ell_ge_one_of_sigma_le_quarter {g : ℝ} (hg0 : 0 < g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3)))
    (hsigma : 2 * g ^ 3 ≤ (1 : ℝ) / 2) :
    (1 : ℝ) ≤ ell g := by
  set x := 2 * g ^ 3
  have hx0 : 0 ≤ x := by positivity
  have h1x : 0 < 1 - x := by linarith [hsigma]
  set t := (1 - x) ^ ((1 : ℝ) / 3)
  have ht0 : 0 ≤ t := Real.rpow_nonneg (le_of_lt h1x) _
  have htpos : 0 < t := Real.rpow_pos_of_pos h1x _
  set ρ := t ^ 2
  have hρpos : 0 < ρ := by positivity
  have hx_t : x = 1 - t ^ 3 := by
    have hbase : 0 ≤ 1 - x := le_of_lt h1x
    have hpow : t ^ 3 = 1 - x := by
      simp only [t]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
      norm_num
    linarith [hpow]
  have hle : ρ * (1 - ρ) ≤ (2 / 3) * x :=
    rho_one_sub_le ht0 hx_t rfl
  have hcube := g_sq_ge_four_thirds_cube hg0 hgdom
  have hprod : ρ * (1 - ρ) ≤ g ^ 2 := by
    have hxg : (2 / 3) * x = (4 / 3) * g ^ 3 := by simp only [x]; ring
    linarith [hle, hcube, hxg]
  have hρ_def : ρ = rho g := by
    simp only [ρ, t, rho, x]
    have hbase : 0 ≤ 1 - 2 * g ^ 3 := le_of_lt h1x
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase]
    norm_num
  simp only [ell, ← hρ_def]
  exact ell_ge_one_of hρpos hprod

/-- Package: AM–GM zone gives `prop_V3` with `a_min = 2g`. -/
theorem prop_V3_on_AMGM_zone (g : ℝ) (hg : 0 < g)
    (hge : (4 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3))) :
    Xi g (2 * g) < (3 : ℝ) / 4 :=
  prop_V3_AMGM g hg hge hgdom

/-- On `σ ≤ 1/4`, `ell g ≥ 1`, hence `prop_V3` applies with lower bound `ell g`. -/
theorem prop_V3_of_ell (g : ℝ) (hg : 0 < g)
    (hgdom : g ≤ (3 : ℝ) ^ (-((1 : ℝ) / 3)))
    (hsigma : 2 * g ^ 3 ≤ (1 : ℝ) / 2) :
    Xi g (ell g) < (3 : ℝ) / 4 :=
  prop_V3 g (ell g) hg hgdom (ell_ge_one_of_sigma_le_quarter hg hgdom hsigma)

end LeanEhpD3.AMin
