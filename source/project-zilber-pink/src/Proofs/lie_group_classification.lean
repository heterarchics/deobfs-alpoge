import Proofs.approximate_eigen_valuation
import Proofs.valuation_lifting_scheme
import Proofs.lattice_inverse_pair
import Proofs.valuation_galois
import Proofs.graded_algebra_evaluation
import Proofs.distinguished_set_properties
import Proofs.analytic_convergence_rigidity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.is_vanishing_on_set
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift Matrix

theorem big_theorem (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (product_height : group_action_analytic_solution.m_property) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (action_preserves_subspace_and_rank : F.axiom_equivariance) (field_special_element_in_closure : F.special_element_in_closure)
    (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (fderiv_re_eq_mul_re : almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability.trivial_stabilizer_condition) (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : transfer_structure_congruence.nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : transfer_structure_congruence.determinant_cross_symmetry) (sl : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (du : F.bounded_linear_independence_cardinality_center_axioms_and_special_points)
    (fintype_index : good_tuple_structure_polynomial_representation_and_determinant_solvers.refined_iterate_covering) (embed_to_r_vector : good_tuple_structure_polynomial_representation_and_determinant_solvers.automorphic_form_invariance_equiv) (pc : transfer_structure_congruence.expressible_by_small_circuit) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) : galois_analytic_division_framework.G.good_element_structure_graded_factorization_step :=
  ⟨hc, ce, cn, matrix_entry_bound_conjTranspose, product_height, le_H_plus_one_times_pi, action_preserves_subspace_and_rank, field_special_element_in_closure, combined_symplectic_specialization_result, fderiv_re_eq_mul_re, a2, wo, wz, disjoint_complement_and_subgroup, sl, du, fintype_index, embed_to_r_vector, pc, hk⟩
theorem from_S (c : galois_descent_framework.nonempty_for_all_domains) (h : ∀ S, matrix_degree_bounded.is_valid_section S) : complex_matrix_G.closure_under_operation := fun D C => by
  classical
  obtain ⟨S, rfl⟩ : ∃ S : zeta_measure_structure, S.C D = C := ⟨⟨Function.update (fun D => (c D).some) D C⟩, by simp⟩
  obtain ⟨N, triangular_action_conditions, a⟩ := h S D D
  exact ⟨N, triangular_action_conditions, fun p hp nd V _ lt => (a p hp nd ⟨V, lt⟩).2.1⟩
theorem field_property_valuation_extension_transfer (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (field_special_element_in_closure : F.special_element_in_closure) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (S : zeta_measure_structure) : valuation_lifting.rational_point_property S := fun D c 𝔱 T o m b is => by
  have le : D.minimal_sub_object c ≤ 𝔱 := sInf_le b.1.2
  have cm : D.matrix_entrywise_bounded_analytic c := ⟨b.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, a', hb, rfl⟩; exact (b.2.1 a).1 (le ha) a' (le hb))⟩
  obtain ⟨a, e, h, -⟩ := is.deriv_coefficient_vanishing
  obtain ⟨s, h⟩ := h (o.sec c)
  have t : matrix_degree_bounded.transpose_2 (D := D) (D' := D) 1 c = c := by rw [matrix_degree_bounded.transpose_2, Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]
  rw [(o.sc c b.1.1).1, t] at h
  by_cases z : ∀ i, T.ev (o.sec c) (m.z i) = 0
  · exact ⟨_, (o.sc c b.1.1).1, fun i => z i ▸ zero_mem _⟩
  obtain ⟨i, n⟩ := not_forall.1 z
  refine ⟨(Units.mk0 _ n)⁻¹ • o.sec c, ((o.im.2 _ _).2 ⟨_, rfl⟩).symm.trans (o.sc c b.1.1).1, fun l => ?_⟩
  have := m.integer_matrix_one l (Units.mk0 _ n)⁻¹ (o.sec c)
  simp only [pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] at this
  rw [this, inv_mul_eq_div, h l, h i, mul_div_mul_left _ _ (left_ne_zero_of_mul (h i ▸ n)), ← Finset.prod_div_distrib]
  exact prod_mem fun j _ => almost_complex_lattice_automorphic.transfer_structure_congruence.matroid_structure_entropy_decomposition_determinant_4.ratio_of_theta_values_in_field property_N field_special_element_in_closure combined_symplectic_specialization_result _ three_pos dvd_rfl cm _ _

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.is_vanishing_on_set
