import Proofs.involution_height_bound
import Proofs.growth_bound_predicates_2
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure multiplicative_submultiplicative irreducibility_and_nonzero)
open N.A (quasi_parallelogram_law cartan_involution_structure filtration_structure_filtration_weight_decomposition Dual analytic_continuation_data spectral_gap_data to_onnf_abbrev filtered_submodule_membership_filtration_weight_decomposition filtered_submodule_minimal filtered_submodule_antitone basis_element_in_filtered_submodule quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl matrix_entrywise_differentiable_analytic_growth_bounds_2 twisted_bilinear_form_eval ad_kernel_isotropic_subspace)
open scoped N.special_point_condition
variable {D : data_bundle_almost_complex_lattice_automorphic} {T C : ℕ} {x y h : vec_2 D.n ℝ} {t : sq_matrix D.n ℚ}
theorem preservation_under_morphism_holds : preservation_under_morphism_property := fun _ => ⟨3, by norm_num, fun _ _ _ _ _ _ _ _ c s a => fixed_vector_action c s a.1⟩
theorem placeholder_main_reduction_assembly (u : bounded_finite_set_decomposition_property) : hypothesis_c_matrix_determinant_diophantine_approximation := fun n => by
  obtain ⟨c₀, u⟩ := u n
  obtain ⟨c, u⟩ := u 3 n
  refine ⟨1 + c + n + 1 + 1, fun D X l s d B t y a ⟨q, q0, q_bracket_bound, bounded_of_succ⟩ m => ?_⟩
  obtain ⟨𝒯, -, u⟩ := u D (X + B) l s (d.trans (by exact_mod_cast Nat.le_add_right X B)) l
  obtain ⟨T, -, t1, t2, x, h, S⟩ := u y m.1
  have r := (rational_point_implies_lattice_condition a).1
  have e := fixed_vector_action le_rfl S r ⟨q, q0, by omega, bounded_of_succ⟩ m.2
  obtain ⟨P, b, ψ, -, K, eval_mv_poly_map⟩ := existence_of_approximating_polynomial S
  refine ⟨x, ⟨K.1, ?_⟩, K.perturbed_point (by exact_mod_cast t2.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun Z k => ?_⟩
  · have := fixed_point_of_group_action_preserved (h := -h) r (by rw [mulVec_neg, e]) m.2
    rwa [eval_mv_poly_map, conjugate_sandwich_eq_id] at this
  have p : (0 : ℝ) ≤ X + B := by positivity
  have z : (0 : ℝ) ≤ Z := Z.cast_nonneg
  have Y : (2 : ℝ) ≤ X + B + Z + 2 := by linarith
  have sum_bounded_by_next_growth : (T : ℝ) ≤ (X + B + Z + 2) ^ c := by exact_mod_cast t2.trans (Nat.pow_le_pow_left (by omega) c)
  have matrix_right_inverse := (integer_poly_predicate_monotone S k y).trans (product_le_pow_sum Y (product_le_pow_sum Y (i := 1) (by rw [pow_one]; linarith) sum_bounded_by_next_growth T.cast_nonneg)
    ((quadratic_form_bound_on_lattice (X_mem_domain_of_L m.1)).trans (nat_le_pow_main_reduction_assembly l Y)) ((matrix_entry_bound_conjTranspose m.1).twisted_form_nonneg _))
  have matrix_left_inverse := sum_le_pow_succ Y matrix_right_inverse (((quadratic_form_bound_on_lattice (X_mem_domain_of_L K.1)).trans (nat_le_pow_main_reduction_assembly l Y)).trans (computable_pred_nat_le_computable_function_closure_5 Y (by omega)))
  rw [coercion_difference, quadratic_form_equals_bilinear]
  linarith [sum_le_pow_succ Y matrix_left_inverse matrix_left_inverse, (matrix_entry_bound_conjTranspose K.1).f_subadditivity_property y x]
theorem combined_hypotheses_set_a_holds : combined_hypotheses_for_main_result_matrix_determinant_diophantine_approximation := fun _ u _ => placeholder_main_reduction_assembly u
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
