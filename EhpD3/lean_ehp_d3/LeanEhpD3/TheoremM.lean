import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem M — Cauchy–Schwarz bound on the Cardano sum

If `x,y,z > 0`, `xyz = 1` and `x²+y²+z² = 3a`, then
`Σ² ≤ 6a + 4/√a`.
-/

namespace LeanEhpD3.TheoremM

open Real

/-- Cauchy–Schwarz step: `(X + Y)² ≤ 2(X² + Y²)`. -/
theorem two_sq (X Y : ℝ) : (X + Y) ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2) := by
  nlinarith [sq_nonneg (X - Y)]

/-- If `X` is distinguished and `yz = 1/X`. -/
theorem sum_sq_of_pair {X y z a : ℝ}
    (_hX : 0 < X)
    (hprod : y * z = 1 / X)
    (hsq : X ^ 2 + y ^ 2 + z ^ 2 = 3 * a) :
    (X + y + z) ^ 2 ≤ 6 * a + 4 / X := by
  have hpair : y ^ 2 + z ^ 2 = 3 * a - X ^ 2 := by linarith
  have hyz2 : (y + z) ^ 2 = 3 * a - X ^ 2 + 2 / X := by
    have : (y + z) ^ 2 = y ^ 2 + z ^ 2 + 2 * (y * z) := by ring
    rw [this, hpair, hprod]
    ring
  have hCS := two_sq X (y + z)
  have : X ^ 2 + (y + z) ^ 2 = 3 * a + 2 / X := by
    rw [hyz2]; ring
  have h1 : (X + (y + z)) ^ 2 ≤ 2 * (3 * a + 2 / X) := by
    rwa [this] at hCS
  have h2 : 2 * (3 * a + 2 / X) = 6 * a + 4 / X := by ring
  have h3 : X + y + z = X + (y + z) := by ring
  rw [h3, ← h2]
  exact h1

/-- Theorem M, ordered case `x ≥ y`, `x ≥ z`. -/
theorem Sigma_sq_le_ordered {x y z a : ℝ}
    (hx : 0 < x) (_hy : 0 < y) (_hz : 0 < z)
    (_hxy : y ≤ x) (_hxz : z ≤ x)
    (hprod : x * y * z = 1)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 3 * a) :
    (x + y + z) ^ 2 ≤ 6 * a + 4 / x := by
  have hyz : y * z = 1 / x := by
    field_simp [ne_of_gt hx]
    linarith [hprod]
  exact sum_sq_of_pair (X := x) (y := y) (z := z) (a := a) hx hyz
    (by linarith [hsq])

/-- The largest of three nonnegative numbers is at least `√a`. -/
theorem max_ge_sqrt {x y z a : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 3 * a) (_ha : 0 ≤ a) :
    √a ≤ max x (max y z) := by
  set X := max x (max y z)
  have hx' : x ≤ X := le_max_left _ _
  have hyX : y ≤ X := (le_max_left y z).trans (le_max_right _ _)
  have hzX : z ≤ X := (le_max_right y z).trans (le_max_right _ _)
  have hX0 : 0 ≤ X := le_trans hx hx'
  have hnegX : -X ≤ 0 := neg_nonpos.mpr hX0
  have hx2 : x ^ 2 ≤ X ^ 2 := sq_le_sq' (le_trans hnegX hx) hx'
  have hy2 : y ^ 2 ≤ X ^ 2 := sq_le_sq' (le_trans hnegX hy) hyX
  have hz2 : z ^ 2 ≤ X ^ 2 := sq_le_sq' (le_trans hnegX hz) hzX
  have haX : a ≤ X ^ 2 := by nlinarith [hsq]
  exact (Real.sqrt_le_left hX0).mpr haX

/-- Theorem M. -/
theorem Sigma_sq_le {x y z a : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x * y * z = 1)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 3 * a)
    (ha : 0 < a) :
    (x + y + z) ^ 2 ≤ 6 * a + 4 / √a := by
  have hx0 : 0 ≤ x := le_of_lt hx
  have hy0 : 0 ≤ y := le_of_lt hy
  have hz0 : 0 ≤ z := le_of_lt hz
  have ha0 : 0 ≤ a := le_of_lt ha
  have hX := max_ge_sqrt hx0 hy0 hz0 hsq ha0
  rcases le_total y x with hxy | hyx
  · rcases le_total z x with hxz | hzx
    · have hord := Sigma_sq_le_ordered hx hy hz hxy hxz hprod hsq
      have hxge : √a ≤ x := by
        have : max x (max y z) = x :=
          max_eq_left (max_le hxy hxz)
        rwa [this] at hX
      have : 4 / x ≤ 4 / √a :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
          (Real.sqrt_pos.mpr ha) hxge
      linarith [hord, this]
    · have hzx' : x ≤ z := hzx
      have hyz : y ≤ z := le_trans hxy hzx'
      have hprod' : z * x * y = 1 := by
        linarith [hprod]
      have hsq' : z ^ 2 + x ^ 2 + y ^ 2 = 3 * a := by linarith [hsq]
      have hord := Sigma_sq_le_ordered hz hx hy hzx' hyz hprod' hsq'
      have hzge : √a ≤ z := by
        have h1 : max y z = z := max_eq_right hyz
        have : max x (max y z) = z := by
          rw [h1]; exact max_eq_right hzx'
        rwa [this] at hX
      have : 4 / z ≤ 4 / √a :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
          (Real.sqrt_pos.mpr ha) hzge
      have hsum : z + x + y = x + y + z := by ring
      rw [hsum] at hord
      linarith [hord, this]
  · rcases le_total z y with hzy | hyz
    · have hxy' : x ≤ y := hyx
      have hprod' : y * x * z = 1 := by linarith [hprod]
      have hsq' : y ^ 2 + x ^ 2 + z ^ 2 = 3 * a := by linarith [hsq]
      have hord := Sigma_sq_le_ordered hy hx hz hxy' hzy hprod' hsq'
      have hyge : √a ≤ y := by
        have h1 : y = max y z := (max_eq_left hzy).symm
        have h2 : max x y = y := max_eq_right hxy'
        have : max x (max y z) = y := by rw [← h1, h2]
        rwa [this] at hX
      have : 4 / y ≤ 4 / √a :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
          (Real.sqrt_pos.mpr ha) hyge
      have hsum : y + x + z = x + y + z := by ring
      rw [hsum] at hord
      linarith [hord, this]
    · have hxz : x ≤ z := le_trans hyx hyz
      have hyz' : y ≤ z := hyz
      have hprod' : z * x * y = 1 := by linarith [hprod]
      have hsq' : z ^ 2 + x ^ 2 + y ^ 2 = 3 * a := by linarith [hsq]
      have hord := Sigma_sq_le_ordered hz hx hy hxz hyz' hprod' hsq'
      have hzge : √a ≤ z := by
        have h1 : z = max y z := (max_eq_right hyz).symm
        have : max x (max y z) = z := by
          rw [← h1]
          exact max_eq_right hxz
        rwa [this] at hX
      have : 4 / z ≤ 4 / √a :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4)
          (Real.sqrt_pos.mpr ha) hzge
      have hsum : z + x + y = x + y + z := by ring
      rw [hsum] at hord
      linarith [hord, this]

/-- Nonnegative form used after taking square roots. -/
theorem Sigma_le {x y z a : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x * y * z = 1)
    (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 3 * a)
    (ha : 0 < a) :
    x + y + z ≤ √(6 * a + 4 / √a) := by
  have h := Sigma_sq_le hx hy hz hprod hsq ha
  have hnn : 0 ≤ x + y + z := by positivity
  have hrhs : 0 ≤ 6 * a + 4 / √a := by positivity
  exact (Real.le_sqrt_of_sq_le h)

end LeanEhpD3.TheoremM
