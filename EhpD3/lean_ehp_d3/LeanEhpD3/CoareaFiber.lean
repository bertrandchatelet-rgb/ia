import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import LeanEhpD3.Coarea
import LeanEhpD3.CoareaLemmaA
import LeanEhpD3.CoareaLemmaB
import LeanEhpD3.Geometric
import LeanEhpD3.TheoremZ

/-!
# Fibre identification: `SigmaHat = ∑ |xOf|`

Lemma B gives `|x| = 3 |Π|^{1/3} / |u|`, hence the Cardano sum
`SigmaHat = 3 |Π|^{1/3} ∑ 1/|u|` equals the sum of moduli of the
normalized roots.
-/

namespace LeanEhpD3.CoareaFiber

open Complex Polynomial
open LeanEhpD3.Coarea LeanEhpD3.CoareaLemmaA LeanEhpD3.CoareaLemmaB
open LeanEhpD3.Geometric LeanEhpD3.TheoremZ

theorem sum_map_div_const (s : Multiset ℂ) (f : ℂ → ℝ) (c : ℝ) :
    (s.map fun z => f z / c).sum = (s.map f).sum / c := by
  refine Multiset.induction_on s ?_ ?_
  · simp
  · intro a t ih
    simp [ih, add_div]

theorem PiAbs_pos_of_PiC {p : RealNorm} {φ : ℝ} (hPi : PiC p φ ≠ 0) :
    0 < PiAbs p φ := by
  have : Complex.abs (PiC p φ) = PiAbs p φ := abs_PiC p φ
  rw [← this]
  exact Complex.abs.pos_iff.mpr hPi

theorem fiber_term {p : RealNorm} {φ : ℝ} {z : ℂ}
    (hz : z ∈ (cardanoPoly p - C (lam φ)).roots)
    (hPi : PiC p φ ≠ 0) :
    (Complex.abs (eval z (derivative (cardanoPoly p))))⁻¹ =
      Complex.abs (xOf p φ z) / (3 * PiAbs p φ ^ ((1 : ℝ) / 3)) := by
  have hu := uOf_ne_zero_of_PiC hz hPi
  have hderiv := eval_deriv p z
  have hx := abs_xOf (p := p) (φ := φ) (z := z) hPi hu
  have hpos := PiAbs_pos_of_PiC hPi
  have hden : 3 * PiAbs p φ ^ ((1 : ℝ) / 3) ≠ 0 := by
    have : 0 < PiAbs p φ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hpos _
    positivity
  rw [hderiv]
  have : Complex.abs (xOf p φ z) / (3 * PiAbs p φ ^ ((1 : ℝ) / 3)) =
      (Complex.abs (uOf p z))⁻¹ := by
    have habs : Complex.abs (uOf p z) ≠ 0 := Complex.abs.ne_zero hu
    field_simp [hden, habs, hx]
    ring
  exact this.symm

/-- Off the critical locus, `SigmaHat` is the sum of `|xOf|`. -/
theorem SigmaHat_eq_sum_abs {p : RealNorm} {φ : ℝ} (hPi : PiC p φ ≠ 0) :
    SigmaHat p φ =
      ((cardanoPoly p - C (lam φ)).roots.map
        fun z => Complex.abs (xOf p φ z)).sum := by
  have hpos := PiAbs_pos_of_PiC hPi
  have h3 : (3 : ℝ) * PiAbs p φ ^ ((1 : ℝ) / 3) ≠ 0 := by
    have : 0 < PiAbs p φ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hpos _
    positivity
  have hterm : ∀ z ∈ (cardanoPoly p - C (lam φ)).roots,
      (Complex.abs (eval z (derivative (cardanoPoly p))))⁻¹ =
        Complex.abs (xOf p φ z) / (3 * PiAbs p φ ^ ((1 : ℝ) / 3)) :=
    fun z hz => fiber_term hz hPi
  have hmap :
      ((cardanoPoly p - C (lam φ)).roots.map fun z =>
          (Complex.abs (eval z (derivative (cardanoPoly p))))⁻¹) =
        ((cardanoPoly p - C (lam φ)).roots.map fun z =>
          Complex.abs (xOf p φ z) / (3 * PiAbs p φ ^ ((1 : ℝ) / 3))) :=
    Multiset.map_congr rfl hterm
  have hdiv :
      ((cardanoPoly p - C (lam φ)).roots.map fun z =>
          Complex.abs (xOf p φ z) / (3 * PiAbs p φ ^ ((1 : ℝ) / 3))).sum =
        ((cardanoPoly p - C (lam φ)).roots.map fun z =>
          Complex.abs (xOf p φ z)).sum /
          (3 * PiAbs p φ ^ ((1 : ℝ) / 3)) := by
    exact sum_map_div_const _ _ _
  unfold SigmaHat fiberSum
  have hlam : lam φ = Complex.exp ((φ : ℂ) * I) := rfl
  rw [← hlam, hmap, hdiv]
  field_simp [h3]

end LeanEhpD3.CoareaFiber
