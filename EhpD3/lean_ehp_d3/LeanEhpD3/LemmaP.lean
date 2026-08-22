import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma P — algebraic core of the rational parametrization

From `proof_d3_en.md` Lemma P (4): with `m,n > 0`, `n³ − m³ = 1`,
`g = mn`, `s = m² + mn + n²`, one has
`n − m = 1/s`, `1/s² = s − 3g`, and `g = (s³ − 1)/(3 s²)`.
-/

namespace LeanEhpD3.LemmaP

variable {m n : ℝ}

/-- Difference of cubes factorization. -/
theorem diff_cubes :
    (n - m) * (m ^ 2 + m * n + n ^ 2) = n ^ 3 - m ^ 3 := by
  ring

/-- `s` from Lemma P. -/
def s (m n : ℝ) : ℝ := m ^ 2 + m * n + n ^ 2

/-- `g = mn`. -/
def g (m n : ℝ) : ℝ := m * n

theorem s_pos (hm : 0 < m) (hn : 0 < n) : 0 < s m n := by
  dsimp [s]
  nlinarith

/-- Part (4): `n − m = 1/s` when `n³ − m³ = 1`. -/
theorem n_sub_m_eq
    (hm : 0 < m) (hn : 0 < n) (h : n ^ 3 - m ^ 3 = 1) :
    n - m = 1 / s m n := by
  have hs := s_pos hm hn
  have hfac := diff_cubes (m := m) (n := n)
  -- (n-m) s = 1
  have : (n - m) * s m n = 1 := by
    simpa [s, h] using hfac
  field_simp [ne_of_gt hs]
  linarith

/-- `1/s² = (n−m)² = s − 3g`. -/
theorem inv_s_sq
    (hm : 0 < m) (hn : 0 < n) (h : n ^ 3 - m ^ 3 = 1) :
    1 / s m n ^ 2 = s m n - 3 * g m n := by
  have hnm := n_sub_m_eq hm hn h
  have hs := s_pos hm hn
  have h1 : 1 / s m n ^ 2 = (n - m) ^ 2 := by
    rw [hnm]
    field_simp [ne_of_gt hs]
  have h2 : (n - m) ^ 2 = s m n - 3 * g m n := by
    dsimp [s, g]
    ring
  rw [h1, h2]

/-- Closed form `g = (s³ − 1)/(3 s²)`. -/
theorem g_of_s
    (hm : 0 < m) (hn : 0 < n) (h : n ^ 3 - m ^ 3 = 1) :
    g m n = (s m n ^ 3 - 1) / (3 * s m n ^ 2) := by
  have hs := s_pos hm hn
  have hinv := inv_s_sq hm hn h
  have hs0 : s m n ≠ 0 := ne_of_gt hs
  have h3 : 3 * g m n = (s m n ^ 3 - 1) / s m n ^ 2 := by
    have h' : 3 * g m n = s m n - 1 / s m n ^ 2 := by linarith [hinv]
    rw [h']
    field_simp [hs0]
    ring
  have hne3 : (3 : ℝ) ≠ 0 := by norm_num
  apply Eq.symm
  rw [div_eq_iff (mul_ne_zero hne3 (pow_ne_zero 2 hs0))]
  -- goal: s^3 - 1 = g * (3 * s^2)
  have := congrArg (fun t => t * s m n ^ 2) h3
  -- 3g * s^2 = s^3 - 1
  field_simp [hs0] at this
  linarith

/-- Consistency: `A♯ = m² + n² = s − g`. -/
theorem A_sharp_eq (m n : ℝ) :
    m ^ 2 + n ^ 2 = s m n - g m n := by
  dsimp [s, g]
  ring

/-- Consistency: `A♯ − 2g = 1/s²` under Lemma P hypotheses. -/
theorem A_sharp_sub_two_g
    (hm : 0 < m) (hn : 0 < n) (h : n ^ 3 - m ^ 3 = 1) :
    m ^ 2 + n ^ 2 - 2 * g m n = 1 / s m n ^ 2 := by
  have hnm := n_sub_m_eq hm hn h
  have hs := s_pos hm hn
  calc
    m ^ 2 + n ^ 2 - 2 * g m n = (n - m) ^ 2 := by dsimp [g]; ring
    _ = 1 / s m n ^ 2 := by
      rw [hnm]
      field_simp [ne_of_gt hs]

/-- `s ↦ g` is strictly increasing on `(1,∞)` along the parametrization:
`dg/ds = (s⁴ + 2s)/ (3 s⁴) > 0` for `s > 0` (formal derivative of `(s³-1)/(3s²)`). -/
theorem g_deriv_num_pos {s : ℝ} (hs : 0 < s) :
    0 < s ^ 4 + 2 * s := by
  positivity

end LeanEhpD3.LemmaP
