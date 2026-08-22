import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import LeanEhpD3.KappaEps

/-!
# Theorem Z — algebraic reduction (`proof_d3_en.md` Part VI §1)

Weight factorisation `x_σ(1-x_σ) = κ² P_σ(z)` and the closed forms of
`P±`, plus the piecewise radial majorant `Φ` and its positivity on `(0, 3/4]`.
-/

namespace LeanEhpD3.TheoremZ

open Real

/-- Real normalisation: `β₀ = √(1-4κ²)`, `ε = (1-β₀)/2`, `c = 1-ε`. -/
structure RealNorm where
  κ : ℝ
  β₀ : ℝ
  ε : ℝ
  hκ : 0 ≤ κ
  hκ12 : κ ≤ 1 / 2
  hβ : β₀ = √(1 - 4 * κ ^ 2)
  hε : ε = (1 - β₀) / 2

namespace RealNorm

variable (p : RealNorm)

theorem c_eq : (1 - p.ε) = (1 + p.β₀) / 2 := by
  simp only [p.hε]
  ring

theorem kappa_sq : p.κ ^ 2 = p.ε * (1 - p.ε) := by
  have h4 : 0 ≤ 1 - 4 * p.κ ^ 2 := by
    have : 4 * p.κ ^ 2 ≤ 1 := by
      have : p.κ ^ 2 ≤ (1 / 2) ^ 2 := by
        have := sq_le_sq' (by linarith [p.hκ] : -(1 / 2) ≤ p.κ) p.hκ12
        nlinarith
      nlinarith
    linarith
  have hβsq : p.β₀ ^ 2 = 1 - 4 * p.κ ^ 2 := by
    rw [p.hβ, sq_sqrt h4]
  have : p.κ ^ 2 = (1 - p.β₀ ^ 2) / 4 := by nlinarith [hβsq]
  rw [this, p.hε]
  ring

/-- `c := 1 - ε`. -/
noncomputable def c : ℝ := 1 - p.ε

theorem c_pos : 0 < p.c := by
  have hβ0 : 0 ≤ p.β₀ := by
    rw [p.hβ]
    exact sqrt_nonneg _
  have hεle : p.ε ≤ 1 / 2 := by
    simp only [p.hε]
    linarith [hβ0]
  simp only [c]
  linarith [hεle]

theorem beta0_eq_c_sub_eps : p.β₀ = p.c - p.ε := by
  simp only [c, p.hε]
  ring

theorem beta0_eq_one_sub_two_eps : p.β₀ = 1 - 2 * p.ε := by
  simp only [p.hε]; ring

theorem beta0_nonneg : 0 ≤ p.β₀ := by
  rw [p.hβ]; exact sqrt_nonneg _

theorem one_sub_four_kappa_sq_nonneg : 0 ≤ 1 - 4 * p.κ ^ 2 := by
  have : p.κ ^ 2 ≤ (1 / 2) ^ 2 := by
    have := sq_le_sq' (by linarith [p.hκ] : -(1 / 2) ≤ p.κ) p.hκ12
    nlinarith
  nlinarith

theorem beta0_le_one : p.β₀ ≤ 1 := by
  have hle : 1 - 4 * p.κ ^ 2 ≤ 1 := by nlinarith [sq_nonneg p.κ]
  have : √(1 - 4 * p.κ ^ 2) ≤ √(1 : ℝ) := Real.sqrt_le_sqrt hle
  simpa [p.hβ, Real.sqrt_one] using this

theorem eps_nonneg : 0 ≤ p.ε := by
  simp only [p.hε]
  linarith [p.beta0_nonneg, p.beta0_le_one]

theorem eps_le_half : p.ε ≤ 1 / 2 := by
  simp only [p.hε]
  linarith [p.beta0_nonneg]

theorem eps_pos_of_kappa_pos (h : 0 < p.κ) : 0 < p.ε := by
  have h4 := p.one_sub_four_kappa_sq_nonneg
  have hlt : 1 - 4 * p.κ ^ 2 < 1 := by
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos h)]
  have : p.β₀ < 1 := by
    rw [p.hβ]
    have := Real.sqrt_lt_sqrt h4 hlt
    simpa [Real.sqrt_one] using this
  simp only [p.hε]; linarith

/-- `z₊ = 1/ε`, right endpoint of the `+` branch. -/
noncomputable def zPlus (_hε : 0 < p.ε) : ℝ := 1 / p.ε

/-- `z₋ = 1/c`, right endpoint of the `−` branch. -/
noncomputable def zMinus : ℝ := 1 / p.c

theorem zPlus_gt_three_quarters {hε : 0 < p.ε} : (3 : ℝ) / 4 < p.zPlus hε := by
  have hεle : p.ε ≤ 1 / 2 := p.eps_le_half
  have : (2 : ℝ) ≤ 1 / p.ε := (le_div_iff₀ hε).mpr (by linarith [hεle])
  simp only [zPlus]; linarith

theorem zMinus_gt_three_quarters : (3 : ℝ) / 4 < p.zMinus := by
  have hc := p.c_pos
  have hc1 : p.c ≤ 1 := by simp only [c]; linarith [p.eps_nonneg]
  have : (1 : ℝ) ≤ 1 / p.c := (one_le_div₀ hc).mpr hc1
  simp only [zMinus]; linarith

theorem two_eps_add_beta0 : 2 * p.ε + p.β₀ = 1 := by
  rw [p.beta0_eq_one_sub_two_eps]; ring

theorem two_c_sub_beta0 : 2 * p.c - p.β₀ = 1 := by
  simp only [c, p.hε]; ring

end RealNorm

/-- `P₊(z) = 1 + β₀ z - κ² z²`. -/
noncomputable def Pplus (β₀ κ z : ℝ) : ℝ :=
  1 + β₀ * z - κ ^ 2 * z ^ 2

/-- `P₋(z) = 1 - β₀ z - κ² z²`. -/
noncomputable def Pminus (β₀ κ z : ℝ) : ℝ :=
  1 - β₀ * z - κ ^ 2 * z ^ 2

/-- Factorisation `P₊ = (1+c z)(1-ε z)`. -/
theorem Pplus_factor (p : RealNorm) (z : ℝ) :
    Pplus p.β₀ p.κ z = (1 + p.c * z) * (1 - p.ε * z) := by
  simp only [Pplus, RealNorm.c]
  have hk := p.kappa_sq
  have hb : p.β₀ = (1 - p.ε) - p.ε := by
    simp only [p.hε]; ring
  rw [hb, hk]
  ring

/-- Factorisation `P₋ = (1-c z)(1+ε z)`. -/
theorem Pminus_factor (p : RealNorm) (z : ℝ) :
    Pminus p.β₀ p.κ z = (1 - p.c * z) * (1 + p.ε * z) := by
  simp only [Pminus, RealNorm.c]
  have hk := p.kappa_sq
  have hb : p.β₀ = (1 - p.ε) - p.ε := by
    simp only [p.hε]; ring
  rw [hb, hk]
  ring

/-- Branch weight identity: `x(1-x) = κ² P₊` with `x = ε + κ² z`. -/
theorem x_plus_weight (p : RealNorm) (z : ℝ) :
    let x := p.ε + p.κ ^ 2 * z
    x * (1 - x) = p.κ ^ 2 * Pplus p.β₀ p.κ z := by
  intro x
  have hk := p.kappa_sq
  simp only [Pplus, x]
  have hβ : p.β₀ = 1 - 2 * p.ε := by
    simp only [p.hε]; ring
  rw [hβ, hk]
  ring

/-- Branch weight identity: `x(1-x) = κ² P₋` with `x = ε - κ² z`. -/
theorem x_minus_weight (p : RealNorm) (z : ℝ) :
    let x := p.ε - p.κ ^ 2 * z
    x * (1 - x) = p.κ ^ 2 * Pminus p.β₀ p.κ z := by
  intro x
  have hk := p.kappa_sq
  have hβ : p.β₀ = 1 - 2 * p.ε := by
    simp only [p.hε]; ring
  simp only [Pminus, x]
  rw [hβ, hk]
  ring

theorem z_plus_root (p : RealNorm) (hε : p.ε ≠ 0) :
    1 - p.ε * (1 / p.ε) = 0 := by field_simp

theorem z_minus_root (p : RealNorm) (hc : p.c ≠ 0) :
    1 - p.c * (1 / p.c) = 0 := by field_simp

/-- Radial majorant on `(0, 3/4]`. -/
noncomputable def PhiA (z : ℝ) : ℝ :=
  √3 * z ^ (-((1 : ℝ) / 2)) + 1 / 2 - 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ (-((1 : ℝ) / 3))

/-- Radial majorant on `[3/4, ∞)`. -/
noncomputable def PhiB (z : ℝ) : ℝ :=
  (3 : ℝ) / 16 * z⁻¹ + 7 / (4 : ℝ) ^ ((7 : ℝ) / 3) * z ^ (-((4 : ℝ) / 3))

/-- Piecewise `Φ` of Theorem Z (value at `3/4` taken from `PhiA`). -/
noncomputable def Phi (z : ℝ) : ℝ :=
  if z ≤ (3 : ℝ) / 4 then PhiA z else PhiB z

/-- Algebraic rewriting used for positivity: `√z · Φ_A(z)`. -/
noncomputable def PhiA_scaled (z : ℝ) : ℝ :=
  √3 + (1 / 2) * √z - 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ ((1 : ℝ) / 6)

theorem PhiA_scaled_eq {z : ℝ} (hz : 0 < z) :
    √z * PhiA z = PhiA_scaled z := by
  simp only [PhiA, PhiA_scaled]
  have h1 : √z * (√3 * z ^ (-((1 : ℝ) / 2))) = √3 := by
    have : √z * z ^ (-((1 : ℝ) / 2)) = 1 := by
      rw [sqrt_eq_rpow, ← Real.rpow_add hz,
        show (1 : ℝ) / 2 + -((1 : ℝ) / 2) = (0 : ℝ) by ring, Real.rpow_zero]
    calc
      √z * (√3 * z ^ (-((1 : ℝ) / 2))) = √3 * (√z * z ^ (-((1 : ℝ) / 2))) := by ring
      _ = √3 * 1 := by rw [this]
      _ = √3 := by ring
  have h2 : √z * ((1 : ℝ) / 2) = (1 / 2) * √z := by ring
  have h3 :
      √z * (3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ (-((1 : ℝ) / 3))) =
        3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ ((1 : ℝ) / 6) := by
    have : √z * z ^ (-((1 : ℝ) / 3)) = z ^ ((1 : ℝ) / 6) := by
      rw [sqrt_eq_rpow, ← Real.rpow_add hz,
        show (1 : ℝ) / 2 + -((1 : ℝ) / 3) = (1 : ℝ) / 6 by ring]
    calc
      √z * (3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ (-((1 : ℝ) / 3)))
          = 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * (√z * z ^ (-((1 : ℝ) / 3))) := by ring
      _ = 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ ((1 : ℝ) / 6) := by rw [this]
  calc
    √z * (√3 * z ^ (-((1 : ℝ) / 2)) + 1 / 2 -
          3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ (-((1 : ℝ) / 3)))
        = √z * (√3 * z ^ (-((1 : ℝ) / 2))) + √z * (1 / 2) -
          √z * (3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ (-((1 : ℝ) / 3))) := by ring
    _ = √3 + (1 / 2) * √z -
          3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ ((1 : ℝ) / 6) := by
        rw [h1, h2, h3]

/-! ### Positivity of `Φ` on `(0, 3/4]`

With `u = z^{1/6}`: `f(u) = √3 + (1/2)u³ - 3·4^{-1/3}·u`.
On `(0,(3/4)^{1/6}]` the minimum is at the right endpoint; positivity there
reduces to `3 > (6/5)³`.
-/

/-- `3 · 4^{-1/3} · (3/4)^{1/6} = (3/2) · 3^{1/6}`. -/
theorem three_four_rpow_simplify :
    (3 : ℝ) * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * ((3 : ℝ) / 4) ^ ((1 : ℝ) / 6) =
      (3 / 2) * (3 : ℝ) ^ ((1 : ℝ) / 6) := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hsplit : ((3 : ℝ) / 4) ^ ((1 : ℝ) / 6) =
      (3 : ℝ) ^ ((1 : ℝ) / 6) * (4 : ℝ) ^ (-((1 : ℝ) / 6)) := by
    rw [div_rpow (le_of_lt h3) (le_of_lt h4), div_eq_mul_inv]
    congr 1
    exact (Real.rpow_neg (le_of_lt h4) _).symm
  have hpow : (4 : ℝ) ^ (-((1 : ℝ) / 3)) * (4 : ℝ) ^ (-((1 : ℝ) / 6)) =
      (4 : ℝ) ^ (-((1 : ℝ) / 2)) := by
    rw [← Real.rpow_add h4, show -((1 : ℝ) / 3) + -((1 : ℝ) / 6) = -((1 : ℝ) / 2) by ring]
  have hhalf : (4 : ℝ) ^ (-((1 : ℝ) / 2)) = (2 : ℝ)⁻¹ := by
    have hsq : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [← sqrt_eq_rpow, sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)]
      norm_num
    rw [Real.rpow_neg (le_of_lt h4), hsq]
  calc
    (3 : ℝ) * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * ((3 : ℝ) / 4) ^ ((1 : ℝ) / 6)
        = 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) *
            ((3 : ℝ) ^ ((1 : ℝ) / 6) * (4 : ℝ) ^ (-((1 : ℝ) / 6))) := by rw [hsplit]
    _ = 3 * (3 : ℝ) ^ ((1 : ℝ) / 6) *
            ((4 : ℝ) ^ (-((1 : ℝ) / 3)) * (4 : ℝ) ^ (-((1 : ℝ) / 6))) := by ring
    _ = 3 * (3 : ℝ) ^ ((1 : ℝ) / 6) * (4 : ℝ) ^ (-((1 : ℝ) / 2)) := by rw [hpow]
    _ = 3 * (3 : ℝ) ^ ((1 : ℝ) / 6) * (2 : ℝ)⁻¹ := by rw [hhalf]
    _ = (3 / 2) * (3 : ℝ) ^ ((1 : ℝ) / 6) := by ring

/-- Integer certificate: `3 > (6/5)³`. -/
theorem three_gt_six_fifths_cube : (3 : ℝ) > ((6 : ℝ) / 5) ^ 3 := by
  norm_num

/-- `3^{1/3} > 6/5`. -/
theorem three_cbrt_gt_six_fifths : (3 : ℝ) ^ ((1 : ℝ) / 3) > (6 : ℝ) / 5 := by
  have hR : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  have : ((6 : ℝ) / 5) ^ 3 < ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [hR]
    exact three_gt_six_fifths_cube
  exact lt_of_pow_lt_pow_left₀ 3 (by positivity) this

/-- Endpoint form: `PhiA_scaled(3/4) = (5/4)√3 - (3/2)·3^{1/6}`. -/
theorem PhiA_scaled_three_quarters :
    PhiA_scaled ((3 : ℝ) / 4) =
      (5 / 4) * √3 - (3 / 2) * (3 : ℝ) ^ ((1 : ℝ) / 6) := by
  simp only [PhiA_scaled]
  have h4 : √(4 : ℝ) = 2 := by
    rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hsq : √((3 : ℝ) / 4) = √3 / 2 := by
    rw [sqrt_div (by norm_num : (0 : ℝ) ≤ 3), h4]
  have hmid : (1 / 2) * √((3 : ℝ) / 4) = √3 / 4 := by
    rw [hsq]; ring
  rw [hmid, three_four_rpow_simplify]
  ring

/-- `PhiA_scaled(3/4) > 0` via `5 · 3^{1/3} > 6`. -/
theorem PhiA_scaled_three_quarters_pos : 0 < PhiA_scaled ((3 : ℝ) / 4) := by
  rw [PhiA_scaled_three_quarters, sqrt_eq_rpow]
  have h3pos : (0 : ℝ) < 3 := by norm_num
  have hkey : (5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 2) > 6 * (3 : ℝ) ^ ((1 : ℝ) / 6) := by
    have hdiv : (0 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    have h5 : (5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 3) > 6 := by
      have : (6 : ℝ) / 5 < (3 : ℝ) ^ ((1 : ℝ) / 3) := three_cbrt_gt_six_fifths
      nlinarith
    have hpow : (3 : ℝ) ^ ((1 : ℝ) / 2) =
        (3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add h3pos, show (1 : ℝ) / 3 + (1 : ℝ) / 6 = (1 : ℝ) / 2 by ring]
    calc
      (5 : ℝ) * (3 : ℝ) ^ ((1 : ℝ) / 2)
          = 5 * ((3 : ℝ) ^ ((1 : ℝ) / 3) * (3 : ℝ) ^ ((1 : ℝ) / 6)) := by rw [hpow]
      _ = (5 * (3 : ℝ) ^ ((1 : ℝ) / 3)) * (3 : ℝ) ^ ((1 : ℝ) / 6) := by ring
      _ > 6 * (3 : ℝ) ^ ((1 : ℝ) / 6) := mul_lt_mul_of_pos_right h5 hdiv
  have hgoal : (5 / 4) * (3 : ℝ) ^ ((1 : ℝ) / 2) > (3 / 2) * (3 : ℝ) ^ ((1 : ℝ) / 6) := by
    nlinarith [hkey]
  linarith [hgoal]

/-- With `u = z^{1/6}`, `PhiA_scaled(z) = √3 + (1/2)u³ - 3·4^{-1/3}·u`. -/
theorem PhiA_scaled_of_u {z : ℝ} (hz : 0 ≤ z) :
    PhiA_scaled z =
      √3 + (1 / 2) * (z ^ ((1 : ℝ) / 6)) ^ 3 -
        3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * z ^ ((1 : ℝ) / 6) := by
  simp only [PhiA_scaled]
  have hsqrt : √z = (z ^ ((1 : ℝ) / 6)) ^ 3 := by
    rw [sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hz]
    norm_num
  rw [hsqrt]

/-- `(3/4)^{1/3} ≤ 2 · 4^{-1/3}` (cubes: `3/4 ≤ 2`). -/
theorem three_quarters_cbrt_le :
    ((3 : ℝ) / 4) ^ ((1 : ℝ) / 3) ≤ 2 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) := by
  have hL : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ ((1 : ℝ) / 3) := by positivity
  have hR : (0 : ℝ) ≤ 2 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) := by positivity
  refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) hR ?_
  have hl : (((3 : ℝ) / 4) ^ ((1 : ℝ) / 3)) ^ 3 = (3 : ℝ) / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    norm_num
  have hr : (2 * (4 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 = (2 : ℝ) := by
    have h4 : (0 : ℝ) < 4 := by norm_num
    have hpow : ((4 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 = (4 : ℝ) ^ (-(1 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h4)]
      norm_num
    calc
      (2 * (4 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3
          = 8 * ((4 : ℝ) ^ (-((1 : ℝ) / 3))) ^ 3 := by ring
      _ = 8 * (4 : ℝ) ^ (-(1 : ℝ)) := by rw [hpow]
      _ = 8 * (4 : ℝ)⁻¹ := by rw [Real.rpow_neg (le_of_lt h4), Real.rpow_one]
      _ = 2 := by norm_num
  rw [hl, hr]
  norm_num

/-- `u² + uv + v² ≤ 3 v²` when `0 ≤ u ≤ v`. -/
theorem sum_sq_le_three_v_sq {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    u ^ 2 + u * v + v ^ 2 ≤ 3 * v ^ 2 := by
  have : u ^ 2 + u * v + v ^ 2 - 3 * v ^ 2 = (u + 2 * v) * (u - v) := by ring
  have h1 : 0 ≤ u + 2 * v := by nlinarith [hu, huv]
  have h2 : u - v ≤ 0 := by linarith
  nlinarith [this, mul_nonpos_of_nonneg_of_nonpos h1 h2]

/-- `PhiA_scaled` is antitone on `(0, 3/4]`. -/
theorem PhiA_scaled_antitone {z w : ℝ}
    (hz0 : 0 < z) (hw : z ≤ w) (hw' : w ≤ (3 : ℝ) / 4) :
    PhiA_scaled w ≤ PhiA_scaled z := by
  set u := z ^ ((1 : ℝ) / 6)
  set v := w ^ ((1 : ℝ) / 6)
  have hw0 : 0 < w := lt_of_lt_of_le hz0 hw
  have hu0 : 0 ≤ u := by positivity
  have huv : u ≤ v :=
    Real.rpow_le_rpow (le_of_lt hz0) hw (by norm_num : (0 : ℝ) ≤ 1 / 6)
  have hvbound : v ^ 2 ≤ ((3 : ℝ) / 4) ^ ((1 : ℝ) / 3) := by
    have : v ^ 2 = w ^ ((1 : ℝ) / 3) := by
      simp only [v]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hw0)]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow (le_of_lt hw0) hw' (by norm_num)
  have hform_z : PhiA_scaled z =
      √3 + (1 / 2) * u ^ 3 - 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * u := by
    simpa [u] using PhiA_scaled_of_u (le_of_lt hz0)
  have hform_w : PhiA_scaled w =
      √3 + (1 / 2) * v ^ 3 - 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * v := by
    simpa [v] using PhiA_scaled_of_u (le_of_lt hw0)
  rw [hform_z, hform_w]
  have hdiff :
      (√3 + (1 / 2) * v ^ 3 - 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * v) -
        (√3 + (1 / 2) * u ^ 3 - 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * u) =
      (v - u) * ((1 / 2) * (u ^ 2 + u * v + v ^ 2) -
        3 * (4 : ℝ) ^ (-((1 : ℝ) / 3))) := by
    have : v ^ 3 - u ^ 3 = (v - u) * (u ^ 2 + u * v + v ^ 2) := by ring
    linarith [this]
  have hbr : (1 / 2) * (u ^ 2 + u * v + v ^ 2) - 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) ≤ 0 := by
    have hsum := sum_sq_le_three_v_sq hu0 huv
    have h1 : (1 / 2) * (u ^ 2 + u * v + v ^ 2) ≤ (3 / 2) * v ^ 2 := by nlinarith [hsum]
    have h2 : (3 / 2) * v ^ 2 ≤ 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) := by
      have : v ^ 2 ≤ 2 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) :=
        le_trans hvbound three_quarters_cbrt_le
      nlinarith [this]
    linarith
  have hvu : 0 ≤ v - u := sub_nonneg.mpr huv
  have : (√3 + (1 / 2) * v ^ 3 - 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * v) -
      (√3 + (1 / 2) * u ^ 3 - 3 * (4 : ℝ) ^ (-((1 : ℝ) / 3)) * u) ≤ 0 := by
    rw [hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos hvu hbr
  linarith

/-- `PhiA_scaled(z) > 0` for `z ∈ (0, 3/4]`. -/
theorem PhiA_scaled_pos {z : ℝ} (hz0 : 0 < z) (hz : z ≤ (3 : ℝ) / 4) :
    0 < PhiA_scaled z :=
  lt_of_lt_of_le PhiA_scaled_three_quarters_pos (PhiA_scaled_antitone hz0 hz le_rfl)

/-- `PhiA(z) > 0` for `z ∈ (0, 3/4]`. -/
theorem PhiA_pos {z : ℝ} (hz0 : 0 < z) (hz : z ≤ (3 : ℝ) / 4) :
    0 < PhiA z := by
  have hsc := PhiA_scaled_pos hz0 hz
  have hsqrt : 0 < √z := sqrt_pos.mpr hz0
  have heq : √z * PhiA z = PhiA_scaled z := PhiA_scaled_eq hz0
  have hmul : 0 < √z * PhiA z := by rwa [heq]
  exact pos_of_mul_pos_right hmul (le_of_lt hsqrt)

/-- `Φ(z) > 0` for `z ∈ (0, 3/4]` (uses the `PhiA` branch). -/
theorem Phi_pos_of_le_three_quarters {z : ℝ} (hz0 : 0 < z) (hz : z ≤ (3 : ℝ) / 4) :
    0 < Phi z := by
  simp only [Phi, if_pos hz]
  exact PhiA_pos hz0 hz

/-- `PhiB(z) > 0` for `z > 0` (both terms positive). -/
theorem PhiB_pos {z : ℝ} (hz : 0 < z) : 0 < PhiB z := by
  simp only [PhiB]
  have h1 : 0 < (3 : ℝ) / 16 * z⁻¹ := by positivity
  have h2 : 0 < 7 / (4 : ℝ) ^ ((7 : ℝ) / 3) * z ^ (-((4 : ℝ) / 3)) := by positivity
  linarith

end LeanEhpD3.TheoremZ
