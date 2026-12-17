import Proofs.adic_embedding_rigidity
import Proofs.lie_algebra_local_data
import Proofs.lie_adjugation_padic_approx
import Proofs.galois_descent_valuation_6

set_option autoImplicit false
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
variable (S : zeta_measure_structure)

def condition_set_a : Prop := p_adic_log_spectrum_bound → E.arc_relation_property → diophantine_valuation_approximation.arith_frob_at_existence → ring_homomorphism_properties → expressible_by_small_shifted_circuit.uniqueness_via_bilinear_form → expressible_by_small_shifted_circuit.unit_eigenvalue_condition → expressible_by_small_shifted_circuit.exists_torsion_bound → expressible_by_small_shifted_circuit.base_data_existence_prop → expressible_by_small_shifted_circuit.power_series_order_bound S → filtration_structure_module_map_teichmuller_2.subgroup_intersection_property S → subgroup_intersection_property S
def condition_set_b : Prop := killing_implies_complemented_lattice → lie_algebra_killing_property → uniform_conjugation_bound → p_adic_log_spectrum_bound → arith_frob_at_existence → domain_structural_conditions → unitary_finite_order_is_real → hypothesis_pairwise → real_transfer_property → transfer_structure_congruence.valid_pair_exists_for_all_g → uniform_diophantine_structural_data.unipotent_approximation_property S → lie_adjugation_intertwining.p_adic_membership_claim S → bounded_degree_extension_property_lie_adjoint_and_bilinear_forms S →
  stable_subalgebra_property S → adjoin_closure_property S
def condition_set_c : Prop := p_adic_log_spectrum_bound → E.arc_relation_property → diophantine_valuation_approximation.arith_frob_at_existence → E.congruence_subgroup_bound → uniform_diophantine_structural_data.prime_existence_in_cover → lie_adjugation_intertwining.existence_of_c_n S → E.discriminant_log_bound_frobenius_height_conjectures S → E.base_data_existence_prop S → lie_adjugation_intertwining.bounded_norm_at_origin_property S → domain_structural_conditions → stable_subalgebra_property S →
  adjoin_closure_property S → existence_x S
def condition_set_d : Prop := arith_frob_at_existence → domain_structural_conditions → unitary_finite_order_is_real → hypothesis_pairwise → bounded_degree_bound_property_equivariant_pair_congruence → transfer_structure_congruence.relation_preservation_under_U → E.definition_coefficient_bounds_4 S → bounded_degree_extension_property_lie_adjoint_and_bilinear_forms S → adjoin_closure_property S → existence_x S → bounded_set_finiteness S → existence_of_galois_span_family S

theorem main_implication_of_conditions (w : killing_implies_complemented_lattice) (r : lie_algebra_killing_property) (fx : uniform_conjugation_bound) (theta_log_map : p_adic_log_spectrum_bound) (pr : transfer_carlson_bound) (lc : bounded_degree_bound_property_equivariant_pair_congruence) (pl : arith_frob_at_existence) (trace_zero_sl2_subalgebra : domain_structural_conditions) (re : unitary_finite_order_is_real) (sp : hypothesis_pairwise)
    (t_is_divisible_by_p : real_transfer_property) (unit_l_adic_element : transfer_structure_congruence.relation_preservation_under_U) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (triple_y_one_one_y_inv : homomorphism_compatibility) (t1 : ring_homomorphism_properties) (en : Top.reduction_existence) (s0 : transfer_structure_congruence.valid_pair_exists_for_all_g) (ch : E.arc_relation_property) (ad_H_is_diagonalizable : diophantine_valuation_approximation.arith_frob_at_existence)
    (dvd_map : E.congruence_subgroup_bound) (f_preserves_bound : uniform_diophantine_structural_data.prime_existence_in_cover) (height_zero_real : subgroup_intersection_property S) (ht : uniform_diophantine_structural_data.unipotent_approximation_property S) (rk : lie_adjugation_intertwining.p_adic_membership_claim S) (submonoid_element_is_nonsingular : lie_adjugation_intertwining.existence_of_c_n S) (inverse_right_mul_eq_one : E.discriminant_log_bound_frobenius_height_conjectures S)
    (go : E.base_data_existence_prop S) (ce : lie_adjugation_intertwining.bounded_norm_at_origin_property S) (twisted_eval_hom : E.definition_coefficient_bounds_4 S) (a : main_bounded_degree_implication S) (b : stable_subalgebra_implication S) (g : condition_set_b S) (t : condition_set_c S)
    (f : radius_bound_implication S) (c : ext_implies_property_a S) (l : condition_set_d S) (e : conditional_main_property_a S) : Top.prop_universe_bound S :=
  have a := a w pr t_is_divisible_by_p unit_l_adic_element
  have b := b theta_log_map matrix_conjugate triple_y_one_one_y_inv t1 unit_l_adic_element en height_zero_real
  have g := g w r fx theta_log_map pl trace_zero_sl2_subalgebra re sp t_is_divisible_by_p s0 ht rk a b
  have t := t theta_log_map ch ad_H_is_diagonalizable dvd_map f_preserves_bound submonoid_element_is_nonsingular inverse_right_mul_eq_one go ce trace_zero_sl2_subalgebra b g
  e trace_zero_sl2_subalgebra twisted_eval_hom (c pl trace_zero_sl2_subalgebra t) (l pl trace_zero_sl2_subalgebra re sp lc unit_l_adic_element twisted_eval_hom a g t (f w pl g t))

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
