import LeanEhpD3.Quadratures
import LeanEhpD3.TheoremW
import LeanEhpD3.Master
import LeanEhpD3.V3
import LeanEhpD3.Cw
import LeanEhpD3.TheoremZ
import LeanEhpD3.TheoremLambda
import LeanEhpD3.LambdaQuad
import LeanEhpD3.WeightMono
import LeanEhpD3.BetaBound
import LeanEhpD3.DeltaRoute1
import LeanEhpD3.ZoneBound
import LeanEhpD3.DeltaPrime
import LeanEhpD3.DeltaPrimeBound
import LeanEhpD3.Geometric
import LeanEhpD3.GammaBeta
import LeanEhpD3.DeltaPrimeId
import LeanEhpD3.Conjecture

/-!
# Axiom audit

Machine-checked statement that the load-bearing theorems of the project depend
only on Lean's three standard axioms (`propext`, `Classical.choice`,
`Quot.sound`) — in particular **not** on `sorryAx`, and **not** on
`Lean.ofReduceBool` (which `native_decide` would introduce).

Each `#guard_msgs` block makes the build **fail** if the axiom set of the quoted
theorem ever changes, so this file is a regression test, not documentation.
-/

namespace LeanEhpD3.Audit

/-- info: 'LeanEhpD3.Quadratures.W1_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Quadratures.W1_closed

/-- info: 'LeanEhpD3.Quadratures.W2_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Quadratures.W2_closed

/-- info: 'LeanEhpD3.Quadratures.W3_ge_rational' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Quadratures.W3_ge_rational

/-- info: 'LeanEhpD3.TheoremW.UA_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.TheoremW.UA_le

/-- info: 'LeanEhpD3.Quadratures.W3_ge_k4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Quadratures.W3_ge_k4

/-- info: 'LeanEhpD3.TheoremW.UA_add_UBof_lt_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.TheoremW.UA_add_UBof_lt_U

/-- info: 'LeanEhpD3.TheoremZ.Phi_pos_of_le_three_quarters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.TheoremZ.Phi_pos_of_le_three_quarters

/-- info: 'LeanEhpD3.Cw.C_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Cw.C_pos

/-- info: 'LeanEhpD3.V3.prop_V3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.V3.prop_V3

/-- info: 'LeanEhpD3.Master.I_over_kappa_lt_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Master.I_over_kappa_lt_U

/-- info: 'LeanEhpD3.LambdaQuad.UA_add_UB_lt_U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.LambdaQuad.UA_add_UB_lt_U

/-- info: 'LeanEhpD3.LambdaQuad.LambdaLog_bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.LambdaQuad.LambdaLog_bracket

/-- info: 'LeanEhpD3.LambdaQuad.hasDerivAt_Fanti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.LambdaQuad.hasDerivAt_Fanti

/-- info: 'LeanEhpD3.LambdaQuad.Lambda_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.LambdaQuad.Lambda_closed

/-- info: 'LeanEhpD3.WeightMono.what_le_wHatOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.WeightMono.what_le_wHatOne

/-- info: 'LeanEhpD3.ZoneBound.IB_le_UBof' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.ZoneBound.IB_le_UBof

/-- info: 'LeanEhpD3.ZoneBound.IA_le_UA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.ZoneBound.IA_le_UA

/-- info: 'LeanEhpD3.ZoneBound.Iover_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.ZoneBound.Iover_le

/-- info: 'LeanEhpD3.DeltaPrime.integral_N_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.DeltaPrime.integral_N_unit

/-- info: 'LeanEhpD3.DeltaPrime.Tpartial_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.DeltaPrime.Tpartial_ge

/-- info: 'LeanEhpD3.Geometric.prop3_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Geometric.prop3_comparison

/-- info: 'LeanEhpD3.BetaBound.Beta_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.BetaBound.Beta_ge

/-- info: 'LeanEhpD3.DeltaRoute1.thr_gt_nineteen_fifths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.DeltaRoute1.thr_gt_nineteen_fifths

/-- info: 'LeanEhpD3.DeltaPrimeBound.Mfun_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.DeltaPrimeBound.Mfun_ge

/-- info: 'LeanEhpD3.Conjecture.master_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Conjecture.master_gap

/-- info: 'LeanEhpD3.Conjecture.ehp_d3_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Conjecture.ehp_d3_family

/-- info: 'LeanEhpD3.Geometric.ellBound_lt_L0_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Geometric.ellBound_lt_L0_of_gap

/-- info: 'LeanEhpD3.Conjecture.ehp_d3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Conjecture.ehp_d3

/-- info: 'LeanEhpD3.Conjecture.leanValidatedFragments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.Conjecture.leanValidatedFragments

/-- info: 'LeanEhpD3.GammaBeta.B56_eq_two_thirds_Beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.GammaBeta.B56_eq_two_thirds_Beta

/-- info: 'LeanEhpD3.DeltaPrimeId.I56_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.DeltaPrimeId.I56_eq

/-- info: 'LeanEhpD3.DeltaPrimeId.integral_Fanti_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanEhpD3.DeltaPrimeId.integral_Fanti_window

end LeanEhpD3.Audit
