import Proofs.bounded_integral_coefficients
import Proofs.prime_ideal_integrality
set_option autoImplicit false

namespace derivation_frame_existence
theorem integral_closure_transcendental_adjoin : valuation_theoretic_facts → trace_span_decomposition := fun _ _ _ _ _ h => ⟨basis_existence_decomposition.one_2 h, fun N _ k => basis_existence_decomposition.computable_binary_composition_computable_function_closure_5 h N k⟩
end derivation_frame_existence
