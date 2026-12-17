import Proofs.empty_module_placeholder
import Proofs.alg_pullback_smul
import Proofs.tensor_product_ring_hom
import Proofs.algebraic_extension_countability
import Proofs.alg_closed_extension_exists
import Proofs.analytic_continuation_property
import Proofs.analytic_continuation_property_2
import Proofs.scheme_morphism_point_transfer
import Proofs.computable_function_closure
import Proofs.additive_spec_hom

namespace divisibility_constraints_full

open NumberField galois_stabilizer_arithmetic kz_exponential_property Matrix Complex MvPolynomial

def complex_scalar_proportional {ι : Type} (x y : ι → ℂ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ x = c • y

end divisibility_constraints_full
