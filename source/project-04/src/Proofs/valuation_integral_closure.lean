import Mathlib
import Proofs.mordell_lang_valuation_roth
import Proofs.valuation_subring_reduction
import Proofs.residue_field_reduction

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace reduction_valuation_roth
open MvPolynomial E291425
noncomputable section

theorem valuation_subring_integral_closure_eq (S : graded_system dual_algebraic_closure_Q) (V : ValuationSubring dual_algebraic_closure_Q) : reduction_ideal S V = ideal_span_over_valuation_subring V S.I := rfl

end
end reduction_valuation_roth
