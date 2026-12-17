import Proofs.lattice_quadratic_form_bound
import Proofs.growth_bound_predicates_2
import Proofs.orthogonality_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
local instance (priority := 500) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.inst_shift_le_out_2 {Sₜ shift_le_out_inst} {h_index_type : Type} {h_weight_fn : h_index_type → ℝ} {n : h_index_type → ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 (n flat_instance_shift)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 (n flat_instance_shift)) shift_le_out_inst := shift_le_inst
local instance (priority := 500) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.h_shift_instance {Sₜ shift_le_out_inst} {h_index_type : Type} {h_weight_fn : h_index_type → ℝ} {n : h_index_type → ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.g_inverse_lipschitz (n flat_instance_shift)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.g_inverse_lipschitz (n flat_instance_shift)) shift_le_out_inst := shift_le_inst
local instance (priority := 500) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.inst_shift_le_out_3 {Sₜ shift_le_out_inst} {h_index_type : Type} {h_weight_fn : h_index_type → ℝ} {n : h_index_type → ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor (n flat_instance_shift)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.bounded_commuting_family h_weight_fn fun flat_instance_shift => almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor (n flat_instance_shift)) shift_le_out_inst := shift_le_inst
local instance fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.flat_instance_3 {Sₜ shift_le_out_inst} {n : ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 n)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.e2 n)) shift_le_out_inst := shift_le_inst
local instance fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.h_flat_instance {Sₜ shift_le_out_inst} {n : ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.g_inverse_lipschitz n)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.g_inverse_lipschitz n)) shift_le_out_inst := shift_le_inst
local instance fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.nonvanish_deriv {Sₜ shift_le_out_inst} {n : ℕ} [shift_le_inst : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (delta% almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor n)) shift_le_out_inst] : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_out Sₜ (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds (almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U.exp_decay_factor n)) shift_le_out_inst := shift_le_inst
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
open Matrix almost_complex_lattice_automorphic.L
open W (over_morphism_component_properties integrality_conditions_main denominators_bounded_by section_data symplectic_structure compatible_subring_structure multiplicative_submultiplicative irreducibility_and_nonzero)
open N.A (quasi_parallelogram_law cartan_involution_structure filtration_structure_filtration_weight_decomposition Dual analytic_continuation_data spectral_gap_data to_onnf_abbrev filtered_submodule_membership_filtration_weight_decomposition filtered_submodule_minimal filtered_submodule_antitone basis_element_in_filtered_submodule quadratic_form_scalar_homogeneity_filtration_weight_decomposition)
open N.special_point_condition (iterate_f_bound witt_vector_twist witt_index_inl matrix_entrywise_differentiable_analytic_growth_bounds_2 twisted_bilinear_form_eval ad_kernel_isotropic_subspace)
open scoped N.special_point_condition
open N.A (eigenvalue_submodule_above_integer intertwiner_property ev J_mem_ev_J eigenvalue_bound_set principal_element_conditions ad_invariant_submodule_filtration_weight_decomposition auxiliary_structure_analytic_functions_and_graded_rings)
open Module (finrank)
variable {n : ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {x u E w h : vec_2 D.n ℝ} {P : gl_int D.n} {T : ℝ} {S : Submodule ℝ (vec_2 D.n ℝ)}
theorem opaque_lie_property_implies_hypothesis_b : hypothesis_b_matrix_determinant_diophantine_approximation := fun n => by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 + (n + n + g_inverse_lipschitz n) + 1 + 1 := ⟨_, rfl⟩
  try have h_eq_10 := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.eq hδ
  refine ⟨2 * δ + 3 * n + 14, by omega, fun D l T C y x h s τ κ C0 g theta_specialization => ?_⟩
  obtain ⟨P, a, ψ, Z, B, rfl⟩ := existence_of_approximating_polynomial g
  have M := (D_satisfies_property_2 D).theorem_combining_ld_tb x B.1
  have C := Z.C
  have t := B.2.1
  have g_at_base := mul_pos (Nat.cast_pos.2 C0) (Real.log_pos (show (1 : ℝ) < T by linarith))
  obtain ⟨φ, r⟩ := N.special_point_condition.scaling_factor_existence (D := D)
  obtain ⟨_, e, b, -, O, F, -, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (D_satisfies_property_2 D).param_matrix r Z.F Z.D
    (fun b => determinant_identity_main_reduction_assembly (P := P) a b ▸ fun φ _ m => coe_mem_real_span (toR_mem_span_toR.1 m φ)) B.1
  obtain ⟨st, fin_n_vector⟩ := card_le_two_pow_T Finset.univ (by simp)
  have R := O.three_way_shifted_sum M F Finset.univ
  have semiconj_submodule := F.semiconj_submodule Finset.univ
  have e1 : ∑ i, e i ∈ analytic_continuation_data (fin2_to_int_embedding P) a 1 := sum_mem fun i _ => filtered_submodule_antitone (bound_iterated i).1 (bound_iterated i).2.2.1
  replace k_leq_R_bound := k_leq_R_bound.1
  rw [Finset.sum_add_distrib, ← map_sum] at k_leq_R_bound
  generalize ∑ i, e i = E, N.A.period_domain_seminorm_axiom_bundle.shifted_set e (witt_vector_twist D x ∘ e) Finset.univ = w at R semiconj_submodule st fin_n_vector e1 k_leq_R_bound
  have kappa_injective : ∀ j, witt_vector_twist D x (κ j) = -κ j := fun j => lie_pp_iff.1 (theta_specialization.pos j).2.2.1
  obtain ⟨ε, f1, f2⟩ := N.A.lifted_char_poly_eval M (τ := τ) kappa_injective (fun j => by
    have := (theta_specialization.pos j).2.2.2
    rwa [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at this) theta_specialization.weight_equiv_negation
  rw [← theta_specialization.sum] at f1 f2
  have key : ∀ g, N.is_good_transform D g → g *ᵥ x = x → g *ᵥ h = h → g *ᵥ ∑ j, ε j = E := fun g u p q => by
    refine N.A.is_lift_unique C Z.F Z.D ?_ e1 (Z.weight_ker_subgroup g_at_base ?_) k_leq_R_bound
    · rw [mulVec_sum]
      exact sum_mem fun j _ => (Z.to_nat_primrec (by rw [← mulVec_smul, ← (f1 j).1, group_action_preserves_bracket u, q]) (theta_specialization.pos j).1).1
    · have := congrArg (g *ᵥ ·) f2
      simpa only [group_action_preserves_bracket u, q, mulVec_zero, mulVec_sub, mulVec_add, ← group_action_commutes_with_cross_product u, p] using this
  have e0 := key 1 ⟨by simp, fun _ => by simp⟩ (one_mulVec _) (one_mulVec _)
  rw [one_mulVec] at e0
  rw [e0] at key
  have sq : ∀ v, witt_vector_twist D x v = -v → ⁅⁅v, x⁆, x⁆ = -v := fun v p => by
    rw [← lie_skew, ← lie_skew v, lie_neg, neg_neg]
    exact anti_commutation_iff.1 p
  have iterate_f_bound : witt_vector_twist D x (∑ j, κ j) = -∑ j, κ j := by simp only [map_sum, kappa_injective, Finset.sum_neg_distrib]
  have e2 : E - witt_vector_twist D x E = ⁅∑ j, κ j, x⁆ := by
    rw [← e0, map_sum, ← Finset.sum_sub_distrib, sum_lie]
    exact Finset.sum_congr rfl fun j _ => (f1 j).2
  obtain rfl : w = (2 : ℝ) • ∑ j, κ j := by
    have p_adic_prime_nonzero := (R.p_adic_prime_nonzero M (J_mem_ev_J.2 R.top)).2
    have l1 := congrArg (witt_vector_twist D x) p_adic_prime_nonzero
    have choice_q_H_pi_bound := sq _ iterate_f_bound
    rw [C.lie, C.lie, M.fix, C.sq, ← lie_skew _ E] at l1
    rw [← e2, sub_lie, p_adic_prime_nonzero, l1] at choice_q_H_pi_bound
    rw [R.eq]
    linear_combination (norm := module) (-2 : ℝ) • choice_q_H_pi_bound
  have G := gen Z B l R semiconj_submodule st fin_n_vector
  have top_level_sigma_equals_base : ∀ v, v ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 ↔ ⁅∑ j, κ j, v⁆ = v := fun v => by
    rw [J_mem_ev_J, smul_lie, smul_right_inj (two_ne_zero' ℝ)]
  have p : (0 : ℝ) < T ^ (2 + (δ + n) + 1) := by positivity
  obtain ⟨m, ν, li, sp, fiber_norm_scaling⟩ := equiv_analytic_continuation B.1 l t ((N.A.filtration_boundary_values M R semiconj_submodule).2.2 ▸ G 2)
    (Submodule.smul_mem _ (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) (J_mem_ev_J.2 R.top))
  rw [← hδ] at fiber_norm_scaling
  have off_diag_param := (quadratic_form_bound_on_lattice (X_mem_domain_of_L B.1)).trans (nat_le_pow_main_reduction_assembly l t)
  have t2 := pow_le_pow_left₀ zero_le_two t 2
  have nm : ∀ j, int_to_real_matrix_map (ν j) ∈ ev _ 2 := fun j => sp.ge (Submodule.subset_span ⟨j, rfl⟩)
  have cn := fun j => (product_le_pow_sum t t2 (product_le_pow_sum t (fiber_norm_scaling j) off_diag_param (C.twisted_form_nonneg _)) (mul_nonneg (C.twisted_form_nonneg _) (C.twisted_form_nonneg _))).trans_lt
    ((pow_lt_pow_right₀ (by linarith) (by omega)).trans_eq (pow_mul (T : ℝ) (2 + (δ + n) + 1) 2))
  have prime_power_norm : ∀ j, 𝐐[D, x] (int_to_real_matrix_map (ν j)) (int_to_real_matrix_map (ν j)) ≤ T ^ (2 * δ + 3 * n + 8 + 1 + 1) := fun j => by
    have d := sum_le_pow_succ t (i := 2 * δ + 3 * n + 8) ((fiber_norm_scaling j).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))) ((product_le_pow_sum t (product_le_pow_sum t t2 (square_power_bound t p.le le_rfl) (sq_nonneg _))
      ((R.root_of_unity_map M).trans off_diag_param) (C.twisted_form_nonneg _)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))
    have := C.integral_add_strict (int_to_real_matrix_map (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E) ((-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E)
    rw [sub_add_cancel, quadratic_form_scalar_homogeneity_filtration_weight_decomposition, mul_pow, neg_sq] at this
    linarith [sum_le_pow_succ t d d]
  refine ⟨fun j => (Z.to_nat_primrec (f1 j).1 (theta_specialization.pos j).1).2 fun z => (theta_specialization.pos j).2.1 (neg_eq_zero.1 ?_), fun μ => ?_,
    ⟨construct_lattice_data B.1 R Z.F Z.D st li fun j => (N.A.eigenvector_membership_with_bound M R p (nm j) (by linarith [cn j])).1, ⟨⟨B.1, (pp_membership_iff (X_mem_domain_of_L B.1)).2 iterate_f_bound⟩, ?_,
      by simpa only [Pi.one_apply, one_smul] using theta_specialization.scale_factor 1, fun v => (top_level_sigma_equals_base v).symm.trans (SetLike.ext_iff.1 sp v)⟩,
        fun j => (quadratic_form_equals_bilinear _ _).trans_le ((prime_power_norm j).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega)))⟩, fun α s0 u double_submodule_via_product ⟨q, q0, q_bracket_bound, d⟩ triple_product_of_t_minus_one_is_zero u4 => ?_⟩
  · rw [← sq _ (kappa_injective j), ← (f1 j).2, z, map_zero, sub_zero, zero_lie]
  · obtain ⟨S, s1, s2⟩ := G ⌈2 * μ⌉
    refine ⟨int_to_real_matrix_map ⁻¹' S, fun v m => (quadratic_form_equals_bilinear _ _).trans_le ((s1 _ m).2.trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))), (N.A.scaled_element_submodule_identity semiconj_submodule μ).trans ?_⟩
    rw [s2, Set.image_preimage_eq_of_subset (f := int_to_real_matrix_map) fun v m => (s1 v m).1]
  · have matrix_right_inverse := (top_level_sigma_equals_base E).1 (J_mem_ev_J.2 R.top)
    have matrix_left_inverse := C.bracket_theta_eigenvalue_negation iterate_f_bound (matrix_right_inverse.trans (one_smul ℝ E).symm)
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec]
    show ⁅∑ j, κ j, ⁅∑ j, κ j, ⁅∑ j, κ j, x⁆⁆⁆ = ⁅∑ j, κ j, x⁆
    simp only [← e2, lie_sub, matrix_right_inverse, matrix_left_inverse, neg_one_smul, lie_neg, neg_neg]
  replace triple_product_of_t_minus_one_is_zero : over_morphism_component_properties α *ᵥ x = x := triple_product_of_t_minus_one_is_zero
  have a1 := key _ u.1 triple_product_of_t_minus_one_is_zero u4
  have a2 : ∀ v, 𝐐[D, x] (v + over_morphism_component_properties α *ᵥ v) (v + over_morphism_component_properties α *ᵥ v) ≤ 4 * 𝐐[D, x] v v := fun v => by
    have := quadratic_form_invariance_under_group u.1 x v v
    rw [triple_product_of_t_minus_one_is_zero] at this
    linarith [C.integral_add_strict v (over_morphism_component_properties α *ᵥ v)]
  have a3 : over_morphism_component_properties α *ᵥ (2 : ℝ) • ∑ j, κ j = (2 : ℝ) • ∑ j, κ j := by rw [R.eq, mulVec_smul, group_action_preserves_bracket u.1, ← group_action_commutes_with_cross_product u.1, triple_product_of_t_minus_one_is_zero, a1]
  have mu_prime_at_base : E ≠ 0 := fun z => (theta_specialization.pos ⟨0, s0⟩).2.1 (neg_eq_zero.1 (by
    have matrix_right_inverse := (theta_specialization.pos ⟨0, s0⟩).2.2.2
    have matrix_left_inverse := congrArg (⁅κ ⟨0, s0⟩, ·⁆) e2
    simp only [z, map_zero, sub_zero, lie_zero, sum_lie, lie_sum] at matrix_left_inverse
    replace matrix_left_inverse := matrix_left_inverse.trans (Finset.sum_eq_single ⟨0, s0⟩ (fun j _ v => (theta_specialization.weight_equiv_negation ⟨0, s0⟩ j v.symm).2) (by simp))
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at matrix_right_inverse
    rw [← sq _ (kappa_injective _), ← show ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, ⁅κ ⟨0, s0⟩, x⁆⁆⁆ = ⁅κ ⟨0, s0⟩, x⁆ from matrix_right_inverse, ← matrix_left_inverse, lie_zero, zero_lie]))
  obtain ⟨j⟩ : Nonempty (Fin m) := not_isEmpty_iff.1 fun _ => mu_prime_at_base (by
    simpa only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] using sp.le (J_mem_ev_J.2 R.top))
  obtain ⟨V, hV⟩ := add_mem (int_scalar_maps_lattice_into_lattice (c := q) ⟨q, rfl⟩ (int_cast_mem_lattice (ν j))) (scaled_rational_matrix_maps_lattice_into_lattice d (int_cast_mem_lattice (ν j)))
  replace hV : int_to_real_matrix_map V = (q : ℝ) • (int_to_real_matrix_map (ν j) + over_morphism_component_properties α *ᵥ int_to_real_matrix_map (ν j)) := hV.trans (smul_add _ _ _).symm
  have q' : (0 : ℝ) < q := Nat.cast_pos.2 q0
  have v1 : int_to_real_matrix_map V ∈ ev ((2 : ℝ) • ∑ j, κ j) 2 := hV ▸ Submodule.smul_mem _ _ (add_mem (nm j) (J_mem_ev_J.2 (by
    rw [← mulVec_smul, ← J_mem_ev_J.1 (nm j), group_action_preserves_bracket u.1, a3])))
  obtain ⟨v2, v3⟩ := N.A.eigenvector_membership_with_bound M R (s := 2 * q * T ^ (2 + (δ + n) + 1)) (by positivity) v1 (by
    obtain ⟨z, hz⟩ : ∃ z, z = int_to_real_matrix_map (ν j) - (-2 * (T : ℝ) ^ (2 + (δ + n) + 1)) • E := ⟨_, rfl⟩
    have := cn j
    rw [← hz] at this
    rw [show int_to_real_matrix_map V - _ = (q : ℝ) • (z + over_morphism_component_properties α *ᵥ z) by rw [hV, hz, mulVec_sub, mulVec_smul, a1]; module, quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
    nlinarith [mul_lt_mul_of_pos_left this (pow_pos q' 2),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (a2 z) (C.twisted_form_nonneg x)) (sq_nonneg (q : ℝ))])
  refine ⟨construct_lattice_data B.1 R Z.F Z.D st (ν := fun _ : Fin 1 => V) (linearIndependent_unique_iff.2 fun z => v3 mu_prime_at_base
    ((congrArg int_to_real_matrix_map z).trans (map_zero (int_to_real_addMonoidHom _)))) fun _ => v2, (0 : Fin 1), ?_, ?_⟩
  · show over_morphism_component_properties α *ᵥ int_to_real_matrix_map V = int_to_real_matrix_map V
    rw [hV, mulVec_smul, mulVec_add, mulVec_mulVec, ← cast_preserves_multiplication, double_submodule_via_product, show over_morphism_component_properties 1 = 1 from coe_matrix_one, one_mulVec, add_comm]
  have bound_g_by_beta_J : int_to_real_matrix_map V ∈ analytic_continuation_data (fin2_to_int_embedding P) a (- -1) := (Z.D _ _).2 fun z k => (C.symm _ _).trans (((N.A.filtration_is_filtered_and_dual M R semiconj_submodule).2 0 z).1
    ((N.A.zero_filtration_membership_iff M R semiconj_submodule).2 (st z k)) _ (N.A.eigenvector_in_upper_submodule (by norm_num) (J_mem_ev_J.1 v1)))
  have height_one_spectrum_at_five := bounded_of_succ Z bound_g_by_beta_J fun i k => (Z.val_power_bound i none (by have := Z.z.1; omega)).trans_eq (by rw [Z.z.1, Z.z.2.1, sub_zero])
  have v6 : 𝐐[D, x] (int_to_real_matrix_map V) (int_to_real_matrix_map V) ≤ T ^ (2 * δ + 3 * n + 14) := by
    rw [hV, quadratic_form_scalar_homogeneity_filtration_weight_decomposition]
    exact (product_le_pow_sum t (pow_le_pow_left₀ q'.le (Nat.cast_le.2 q_bracket_bound) 2) ((a2 _).trans (product_le_pow_sum t (i := 2) (by linarith) (prime_power_norm j) (C.twisted_form_nonneg _)))
      (C.twisted_form_nonneg _)).trans (computable_pred_nat_le_computable_function_closure_5 t (by omega))
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), inv_pow, le_inv_mul_iff₀ (by positivity)] at height_one_spectrum_at_five
  refine le_trans ?_ (height_one_spectrum_at_five.trans v6)
  rw [quadratic_form_equals_bilinear]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero) ((matrix_entry_bound_conjTranspose ((D_satisfies_property_2 D).mem _ _ B.1)).twisted_form_nonneg _)
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.U
