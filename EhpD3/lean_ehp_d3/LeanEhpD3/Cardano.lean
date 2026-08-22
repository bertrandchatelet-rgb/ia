import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import LeanEhpD3.AMGM

/-!
# Cardano layer (Theorem C / Lemma C)

Proved here: the AM–GM lower bound `Σ ≥ 3` when the three moduli multiply to 1.
Trigonometric moments and Theorem D remain for later files.
-/

namespace LeanEhpD3.Cardano

/-- Lemma C: if `|x₁||x₂||x₃| = 1` with positive moduli, then `Σ ≥ 3`. -/
theorem Sigma_ge_three
    {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hprod : x * y * z = 1) :
    (3 : ℝ) ≤ x + y + z :=
  AMGM.sum_ge_three_of_mul_one hx hy hz hprod

end LeanEhpD3.Cardano
