import Proofs.transcendental_degree_conjectures

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable

theorem core_conjunction (h1 : extended_scheme_implies_frame_degree_bound) (h2 : extended_scheme_implies_transcendental_rank_bound) (h3 : extended_scheme_implies_frame_transfer) (h4 : phi_property) (h5 : rank_two_boundedness_prop) (reduction_coordinate_height_dichotomy : main_theorem_hypotheses_implies_weight_bound)
    (h7 : long_chain_implies_transcendental_degree_lower_bound) (z_sub_x_ne_zero : wittrig_weight_implies_intermediate_field_transcendental) (h_sub_ne_zero : moduli_problem_main_implication) (k : main_prop_structure) (b : height_bounded_by) :
    frame_degree_bound_conjecture ∧ transcendental_degree_lower_bound_conjecture ∧ intermediate_field_transcendental_conjecture ∧ moduli_field_extension_hypothesis :=
  have v := h3 k
  have f := h4 k v
  ⟨h1 k, h7 k b (h1 k) (h2 k) v f (h5 k f), z_sub_x_ne_zero k f (reduction_coordinate_height_dichotomy k v f), h_sub_ne_zero k v f⟩

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable
