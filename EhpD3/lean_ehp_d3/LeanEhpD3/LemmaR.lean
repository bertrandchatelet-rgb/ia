import Mathlib.Tactic.Ring

/-!
# Lemma R — cleared polynomial identity

From `proof_d3_en.md`: after writing fractions with denominator 4,
`(1 + 5u/4)² − (1+u)³(1 − u/4)² = (u³/16)(5 + 5u − u²)`
is equivalent to the integer identity below.
-/

namespace LeanEhpD3.LemmaR

/-- Cleared form of the Lemma R polynomial identity. -/
def lhs (u : Int) : Int :=
  (4 + 5 * u) ^ 2 - (1 + u) ^ 3 * (4 - u) ^ 2

def rhs (u : Int) : Int :=
  u ^ 3 * (5 + 5 * u - u ^ 2)

/-- Full identity (Mathlib `ring`). -/
theorem poly_identity (u : Int) : lhs u = rhs u := by
  simp [lhs, rhs]
  ring

end LeanEhpD3.LemmaR
