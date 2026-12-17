import Proofs.main_assumptions_bundle
import Proofs.good_reduction_height
import Proofs.hilbert_irreducibility_criterion

namespace derivation_frame_existence

theorem trace_embedding_properties (hm : height_bounds_and_homogenization) (l : main_axiom_structure) (g : second_branch_implication_chain) (x : bounded_height_framework) : finite_witness_bounded_limit ∧ computable_height_bound_exists_computable_height_bounds_4 ∧ computable_integer_coefficient_bound_exists_computable_height_bounds_4 ∧
    field_galois_approximation.height_bound_theorem ∧ field_galois_approximation.computable_enumeration_number_fields ∧ field_galois_approximation.finite_homogeneous_substitution_property_derivation_frame_existence_3 ∧ field_galois_approximation.homogeneous_valuation_dichotomy :=
  have h := bounded_height_main hm l g x main_assumptions_bundle_conclusion
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2.2, h.2.1⟩

end derivation_frame_existence
