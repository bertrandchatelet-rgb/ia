import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Trigonometric moments for Cardano angles

`mⱼ = cos(ψ + 2πj/3)`:
* `∑ mⱼ = 0`
* `∑ mⱼ² = 3/2`
* `∑ mⱼ³ = (3/4) cos(3ψ)`
-/

namespace LeanEhpD3.Moments

open Real

theorem cos_two_pi_div_three : cos (2 * π / 3) = -1 / 2 := by
  rw [show (2 : ℝ) * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
  ring

theorem sin_two_pi_div_three : sin (2 * π / 3) = √3 / 2 := by
  rw [show (2 : ℝ) * π / 3 = π - π / 3 by ring, sin_pi_sub, sin_pi_div_three]

theorem cos_four_pi_div_three : cos (4 * π / 3) = -1 / 2 := by
  rw [show (4 : ℝ) * π / 3 = π / 3 + π by ring, cos_add_pi, cos_pi_div_three]
  ring

theorem sin_four_pi_div_three : sin (4 * π / 3) = -√3 / 2 := by
  rw [show (4 : ℝ) * π / 3 = π / 3 + π by ring, sin_add_pi, sin_pi_div_three]
  ring

/-- `cos θ + cos(θ+2π/3) + cos(θ+4π/3) = 0`. -/
theorem sum_cos_three (θ : ℝ) :
    cos θ + cos (θ + 2 * π / 3) + cos (θ + 4 * π / 3) = 0 := by
  have h :
      cos θ + cos (θ + 2 * π / 3) + cos (θ + 4 * π / 3)
        = cos θ
            + (cos θ * cos (2 * π / 3) - sin θ * sin (2 * π / 3))
            + (cos θ * cos (4 * π / 3) - sin θ * sin (4 * π / 3)) := by
    simp [cos_add]
  rw [h, cos_two_pi_div_three, sin_two_pi_div_three,
    cos_four_pi_div_three, sin_four_pi_div_three]
  ring

noncomputable def m0 (ψ : ℝ) : ℝ := cos ψ
noncomputable def m1 (ψ : ℝ) : ℝ := cos (ψ + 2 * π / 3)
noncomputable def m2 (ψ : ℝ) : ℝ := cos (ψ + 4 * π / 3)

theorem sum_m (ψ : ℝ) : m0 ψ + m1 ψ + m2 ψ = 0 := by
  simpa [m0, m1, m2] using sum_cos_three ψ

theorem cos_sq (α : ℝ) : cos α ^ 2 = (1 + cos (2 * α)) / 2 := by
  have h := cos_two_mul α
  linarith

private theorem cos_add_eight_pi_div_three (ψ : ℝ) :
    cos (2 * ψ + 8 * π / 3) = cos (2 * ψ + 2 * π / 3) := by
  have h : 2 * ψ + 8 * π / 3 = (2 * ψ + 2 * π / 3) + 2 * π := by ring
  rw [h, cos_add_two_pi]

/-- ∑ cos² = 3/2. -/
theorem sum_m_sq (ψ : ℝ) : m0 ψ ^ 2 + m1 ψ ^ 2 + m2 ψ ^ 2 = (3 : ℝ) / 2 := by
  have h0 := cos_sq ψ
  have h1 := cos_sq (ψ + 2 * π / 3)
  have h2 := cos_sq (ψ + 4 * π / 3)
  have e1 : cos (2 * (ψ + 2 * π / 3)) = cos (2 * ψ + 4 * π / 3) := by ring_nf
  have e2 : cos (2 * (ψ + 4 * π / 3)) = cos (2 * ψ + 8 * π / 3) := by ring_nf
  have e8 := cos_add_eight_pi_div_three ψ
  have hsum : cos (2 * ψ) + cos (2 * ψ + 4 * π / 3) + cos (2 * ψ + 2 * π / 3) = 0 := by
    have := sum_cos_three (2 * ψ)
    linarith
  have hrewrite :
      m0 ψ ^ 2 + m1 ψ ^ 2 + m2 ψ ^ 2
        = (3 + (cos (2 * ψ) + cos (2 * ψ + 4 * π / 3) + cos (2 * ψ + 2 * π / 3))) / 2 := by
    simp only [m0, m1, m2, h0, h1, h2]
    rw [e1, e2, e8]
    ring
  rw [hrewrite, hsum]
  norm_num

theorem cos_cube (α : ℝ) : cos α ^ 3 = (3 * cos α + cos (3 * α)) / 4 := by
  have h := cos_three_mul α
  linarith

private theorem cos_three_shift_two (ψ : ℝ) :
    cos (3 * (ψ + 2 * π / 3)) = cos (3 * ψ) := by
  have : 3 * (ψ + 2 * π / 3) = (3 * ψ) + 2 * π := by ring
  rw [this, cos_add_two_pi]

private theorem cos_three_shift_four (ψ : ℝ) :
    cos (3 * (ψ + 4 * π / 3)) = cos (3 * ψ) := by
  have h : 3 * (ψ + 4 * π / 3) = (3 * ψ + 2 * π) + 2 * π := by ring
  rw [h, cos_add_two_pi, cos_add_two_pi]

/-- ∑ cos³ = (3/4) cos(3ψ). -/
theorem sum_m_cube (ψ : ℝ) :
    m0 ψ ^ 3 + m1 ψ ^ 3 + m2 ψ ^ 3 = (3 / 4) * cos (3 * ψ) := by
  have h0 := cos_cube ψ
  have h1 := cos_cube (ψ + 2 * π / 3)
  have h2 := cos_cube (ψ + 4 * π / 3)
  have e1 := cos_three_shift_two ψ
  have e2 := cos_three_shift_four ψ
  have hsum := sum_m ψ
  have hcomb :
      m0 ψ ^ 3 + m1 ψ ^ 3 + m2 ψ ^ 3
        = (3 * m0 ψ + cos (3 * ψ)) / 4
            + (3 * m1 ψ + cos (3 * ψ)) / 4
            + (3 * m2 ψ + cos (3 * ψ)) / 4 := by
    simp only [m0, m1, m2] at h0 h1 h2 e1 e2 ⊢
    rw [h0, h1, h2, e1, e2]
  rw [hcomb]
  have hlin :
      (3 * m0 ψ + cos (3 * ψ)) / 4
          + (3 * m1 ψ + cos (3 * ψ)) / 4
          + (3 * m2 ψ + cos (3 * ψ)) / 4
        = (3 * (m0 ψ + m1 ψ + m2 ψ) + 3 * cos (3 * ψ)) / 4 := by
    ring
  rw [hlin, hsum]
  ring

end LeanEhpD3.Moments
