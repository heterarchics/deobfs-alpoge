import Proofs.growth_bound_estimates_2
import Proofs.growth_bound_predicates_2
import Proofs.bounded_complexity_conjecture
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix Complex
open matrix_quadratic_form_bounds (triplet_structure matrix_over fin_g_coproduct symm_implies cast_to_complex tau_matrix toR anti_commutes_with_J period_domain_axiom_holds_matrix_quadratic_form_bounds helper_lemma neg_j_times_tau rational_theta_series)
open W (over_morphism_component_properties integrality_conditions_main symplectic_structure p_adic_norm_formula irreducibility_and_nonzero)
open matrix_entrywise_analytic_complex_structure_analytic_matrices (inner_product_of_Z_up integer_cast_bound_at_level)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.Y (grw transformed_data_structure trace_via_single_entries hom_composition_action indicator_nnreal_module_map_teichmuller)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (gamma_decomposition_galois_analytic_approximation)
open R (continuous_linear_map_pi_proj rho_linear_map_apply)
open H (property_N local_index_type G normalized_ratio_power exp_quadratic_approx weight_positive_phragmen_lindelof_decay weight_at_most_one)
open N (is_fixed_point_condition)
open descent_approximation_framework.filtered_ring_approximation (equivariant_function_characterization_filtered_ring_approximation gamma_in_level3_implies_L_property)
open scoped N.special_point_condition
variable {D : data_bundle_almost_complex_lattice_automorphic} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → matrix_over g ℚ} {τ : vec_2 D.n ℝ → triplet_structure g} {x y : vec_2 D.n ℝ} {𝒥 f : vec_2 D.n ℝ → ℂ}
  {Γ : Subgroup (gl_int D.n)} {S : Matrix (fin_g_coproduct g) (Fin g) ℝ}
variable (h : transfer_structure_embedding_tower_proportionality D 1 r τ B q)
include h
variable (coefficient_true_branch : section_retraction_structure D 1 τ p b 𝒥)
include coefficient_true_branch
omit h coefficient_true_branch
theorem main_reduction_assembly (mul_e2_eq_self : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.divisibility_base_property) (gamma_existence_2 : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_property) (lw : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.self_referential_minimal_divisor_alt) (red : self_referential_property) (sg : def_finite_stratification) (up : group_action_compatibility_property) : polynomial_eval_growth_bound_matrix_determinant_diophantine_approximation := fun g => (lw g).compose_bounded_search_witness fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h coefficient_true_branch => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      log_ratio_bounded h coefficient_true_branch L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := existence_of_compatible_subgroup up s h one_pos
  obtain ⟨R, -, hR⟩ := bounded_coset_covering (intersection_subgroup_product_bound L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using p_adic_lift_bound h coefficient_true_branch L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.tag_of 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (transformed_data_structure property_N (gamma_in_level3_implies_L_property z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, kappa_injective⟩ := unit_and_element_exist_for_X L₀
  obtain ⟨C₀, c1, e⟩ := coefficient_true_branch.p_adic_norm_formula
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, eta2_over_eta3_cubed⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ eta2_over_eta3_cubed
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, D4_vec_mul_injective⟩ := u _ d3.2
  have matrix_right_inverse := (s2 (transformed_data_structure property_N (gamma_in_level3_implies_L_property d2) a) (multiplicative_action_instance δ (multiplicative_action_instance γ y)) ⟨t, t0, multiplicative_action_instance δ x, Set.mem_image_of_mem _ a2, (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.transformed_identity_analytic_inverse_branch property_N (gamma_in_level3_implies_L_property d2) a _).symm.subst
    (motive := fun Z => D.structure_morphism_data Z _ _) (matrix_entrywise_analytic_complex_structure_analytic_matrices.Y.transformed_positivity_and_relation property_N (gamma_in_level3_implies_L_property d2) a _ (a.annihilator_is_zero.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have matrix_left_inverse := (kappa_injective _ (element_in_adjoin_from_subring_condition ε' (linear_poly_eval h m))).1 _ (s1 (transformed_data_structure property_N (gamma_in_level3_implies_L_property d2) a))
  rw [← matrix_entrywise_analytic_complex_structure_analytic_matrices.P.action_composition_group_action_height_bounds_2, descent_approximation_framework.filtered_ring_approximation.equivariant_value_invariance H.small_nats_distinct_mod_p_private (L.1 d3.1) m ((equivariant_function_characterization_filtered_ring_approximation.1 hf).2 _ d3.1 _ m), D4_vec_mul_injective y m, H.norm_sq_of_G_eq_j_times_v] at matrix_right_inverse
  rw [norm_power_invariance L₀ _ (linear_poly_eval h m)] at matrix_left_inverse
  generalize exists_renaming_subgroup (matrix_quadratic_form_bounds.multiplicative_action_instance ε'.1 (τ y)) (S (transformed_data_structure property_N (gamma_in_level3_implies_L_property d2) a)) = w at matrix_right_inverse matrix_left_inverse
  haveI : Nonempty (matrix_quadratic_form_bounds.separating_model_data g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have g_at_base := weight_positive_phragmen_lindelof_decay m
  have n0 := (linear_poly_eval h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (pow_step (rational_theta_series M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos g_at_base (p * k))
  calc _ = ‖f y‖ ^ 2 * inner_product_of_Z_up D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * inner_product_of_Z_up D y ^ (p * k) * (nonunit_iff_valuation_lt_one M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * inner_product_of_Z_up D y ^ (p * k) * w ^ (b * k) * (nonunit_iff_valuation_lt_one M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (nonunit_iff_valuation_lt_one M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right matrix_right_inverse (by rw [nonunit_iff_valuation_lt_one]; positivity)
    _ = |C'| * ‖rational_theta_series M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [nonunit_iff_valuation_lt_one]; ring
    _ = _ := by rw [← e y (X_in_W_level_set m)]; ring⟩
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
