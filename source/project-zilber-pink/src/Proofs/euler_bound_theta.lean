import Proofs.parameter_relation_monotone
import Proofs.ackermann_growth_bound
import Proofs.polynomial_growth_bounds_2
import Proofs.siegel_lemma_theta_bound

set_option autoImplicit false

noncomputable section
namespace good_triples_height.G
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.N approximation_growth_bounds approximation_growth_bounds.G Matrix

theorem euler_bound_shifted {k g M : ℕ} (h : OpSubgroupStructure k g M) : growth_param_conditions (g + 65536) ∧ (∀ a, 0 < a → a ≤ E k (g + 65536) → a ∣ M) ∧
    E k (g + 65536) ≤ M :=
  ⟨Nat.le_add_left _ _, fun _ h0 l => (Nat.dvd_factorial h0 l).trans h.2,
    (Nat.self_le_factorial _).trans (Nat.le_of_dvd h.1 h.2)⟩

theorem euler_bound_to_target_conclusion (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (nilpotency_transfer_2 : good_uniformization_hypotheses.lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2) (sum_bounded_by_next_growth : good_uniformization_hypotheses.irreducible_triple_structure) (conn : good_uniformization_hypotheses.jacobian_criterion_2) (core_derives_rank_bound : good_uniformization_hypotheses.main_rank_bound_statement)
    (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {g M R : ℕ} (hM : 0 < M) (hR : growth_param_conditions R) (hg : g ≤ R) (dvd_map : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M)
    (h_matroid_closure_2 : E 4 R ≤ M) : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M (E 20 M) := by
  obtain ⟨h_main_bound_2, hbase, hconj, log_height_upper_bound_height_bounds_and_monotonicity, hrel⟩ := root_map_closed_map
  have bM : growth_param_conditions M := (hR.E 4).mono h_matroid_closure_2
  have ceil_ratio_k : g ≤ M := (le_R_implies_le_E 4 hg).trans h_matroid_closure_2
  have height_zero_real := positivity_siegel_theta_bound_2 g
  have r1 := eight_times_le_E1 hR hg
  have submodule_bound : truncated_composition_in_kernel g ≤ M := le_trans (by omega) ((up r1).trans h_matroid_closure_2)
  have d_a_param : ∀ n, n ≤ E 1 R → product_bound_gn g n * composite_bound_g_siegel_theta_bound g ∣ M := fun n hn => dvd_map _ (Nat.mul_pos (positivity_siegel_theta_bound_4 g n) (positivity_siegel_theta_bound_3 g))
    (up (j := 2) (E_add_cancel 1 1 R ▸ product_bound_le_E1 (hR.E 1) (le_R_implies_le_E 1 hg) (by omega) hn))
  obtain ⟨D4_vec_mul_injective, bound_iterated, col_dot_symm⟩ := hbase g (truncated_composition_in_kernel g) M height_zero_real hM ((dvd_mul_right _ _).trans (d_a_param _ (by omega)))
  obtain ⟨-, h_bound_le_threshold, -⟩ := hbase g (8 * truncated_composition_in_kernel g) M (by omega) hM ((dvd_mul_right _ _).trans (d_a_param _ r1))
  have c0 : (0 : ℝ) < 1 / truncated_composition_in_kernel g := by positivity
  rw [show (1 : ℝ) / ((8 * truncated_composition_in_kernel g : ℕ) : ℝ) = 1 / truncated_composition_in_kernel g / 8 by push_cast; ring] at h_bound_le_threshold
  have hL : filtration_pair g M (all_valid_partitions_finset g M) := ⟨hM, D4_vec_mul_injective, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((h_main_bound_2 g).1 τ hτ).imp fun γ h => (h_main_bound_2 g).2 _ h, main_existence_result_matrix_quadratic_form_bounds g _ c0, h_bound_le_threshold⟩
  have s1 := (log_height_upper_bound_height_bounds_and_monotonicity g).2 M hM (dvd_map _ (log_height_upper_bound_height_bounds_and_monotonicity g).1 (le_E4 bounded_by_iterate_99_nested_size hR hg (constant_99_pow4_le_E1 hR)))
  have s2 := and_le_E6 bounded_by_iterate_99_nested_size bM ceil_ratio_k le_rfl (constant_99_pow4_le_E1 bM)
  have q_bracket_bound := (hrel g).2 M hM (dvd_map _ (hrel g).1 (up (le_E1_ackermann_growth_bounds_3_3 hR hg)))
  have pm_identity : rel g M ≤ E 20 M := up (rel_le_E4 bM ceil_ratio_k le_rfl)
  have e1 : c_vertex_element g (truncated_composition_in_kernel g) ≤ E 20 M := up (le_E1_ackermann_growth_bounds_3_2 bM ceil_ratio_k submodule_bound)
  have cancellation_mod_three : N_combined_bound iterated_growth_bounds.size g M ≤ E 20 M := up s2.1
  have existence_bound_nat_param : N_sum_bound iterated_growth_bounds.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := E_geq_R_monotone_lower_bound 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (low_bound_le_K_component bM ceil_ratio_k le_rfl).2
  generalize E 20 M = b at pm_identity e1 cancellation_mod_three existence_bound_nat_param h1 h2 ⊢
  generalize N_combined_bound iterated_growth_bounds.size g M = A at s1 cancellation_mod_three
  generalize N_sum_bound iterated_growth_bounds.size g = B at s1 existence_bound_nat_param
  have e0 : (0 : ℝ) < c_vertex_element g (truncated_composition_in_kernel g) := Nat.cast_pos.2 (by unfold c_vertex_element; positivity)
  have e2 : (c_vertex_element g (truncated_composition_in_kernel g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have g_inverse_lipschitz : 1 / (b : ℝ) ≤ 1 / c_vertex_element g (truncated_composition_in_kernel g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (low_bound_le_K_component hR hg hg).1).trans h_matroid_closure_2, ⟨h1, h2⟩, dvd_map 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    torus_fourier_theta_series.main_divisibility_transfer l1 choice_q_H_pi_bound (fun L h h' => ?_) (hconj g) hM (d_a_param 1 (by omega)), good_uniformization_hypotheses.property_from_finset_condition delta_eq_difference nilpotency_transfer_2 sum_bounded_by_next_growth conn core_derives_rank_bound hL,
    ⟨(h_main_bound_2 g).1, (h_main_bound_2 g).2, submodule_bound.trans h1⟩, bound_iterated, fun τ hτ => ?_, fun τ k _ c₀ y matrix_right_inverse matrix_left_inverse unit_shift_lemma => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨matrix_right_inverse, matrix_left_inverse, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at matrix_left_inverse
    exact ⟨matrix_right_inverse, _, matrix_left_inverse⟩
  · obtain ⟨⟨i, matrix_right_inverse⟩, matrix_left_inverse, unit_shift_lemma⟩ := col_dot_symm τ hτ
    refine ⟨⟨i, g_inverse_lipschitz.trans matrix_right_inverse⟩, fun i => (matrix_left_inverse i).trans e2, fun T hT => (unit_shift_lemma T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right g_inverse_lipschitz
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y matrix_right_inverse matrix_left_inverse unit_shift_lemma).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 cancellation_mod_three)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) existence_bound_nat_param) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, embed_to_r_vector, predicate_from_base_condition⟩ := q_bracket_bound.1 c
    exact ⟨P, p0, embed_to_r_vector.mono pm_identity (pow_le_pow_right₀ one_le_two pm_identity), fun τ hτ s => predicate_from_base_condition s τ hτ⟩
  · obtain ⟨P, p0, embed_to_r_vector, predicate_from_base_condition⟩ := q_bracket_bound.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ embed_to_r_vector).1.trans pm_identity), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, h_mu_property, ← det_transpose]
      exact predicate_from_base_condition s τ hτ

def euler_bound_universal_statement : Prop := ∀ g M, OpSubgroupStructure 5 g M → approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M (E 20 M)

theorem euler_bound_k4 (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (nilpotency_transfer_2 : good_uniformization_hypotheses.lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2) (sum_bounded_by_next_growth : good_uniformization_hypotheses.irreducible_triple_structure) (conn : good_uniformization_hypotheses.jacobian_criterion_2) (core_derives_rank_bound : good_uniformization_hypotheses.main_rank_bound_statement)
    (p1 : linear_recurrence_and_polynomial_bounds.poly_q) {g M : ℕ} (h : OpSubgroupStructure 4 g M) : approximation_growth_bounds.good_function_structure_probabilistic_independence_bounds g M (E 20 M) :=
  euler_bound_to_target_conclusion l1 choice_q_H_pi_bound delta_eq_difference nilpotency_transfer_2 sum_bounded_by_next_growth conn core_derives_rank_bound p1 h.1 (OpSubgroupStructure.tower_one_lower_bound g) (Nat.le_add_right _ _) (fun _ => h.relation_energy_divides_M) h.le

theorem euler_bound_universal_proved (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (nilpotency_transfer_2 : good_uniformization_hypotheses.lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2) (sum_bounded_by_next_growth : good_uniformization_hypotheses.irreducible_triple_structure) (conn : good_uniformization_hypotheses.jacobian_criterion_2) (core_derives_rank_bound : good_uniformization_hypotheses.main_rank_bound_statement)
    (p1 : linear_recurrence_and_polynomial_bounds.poly_q) : euler_bound_universal_statement := fun _ _ h => euler_bound_k4 l1 choice_q_H_pi_bound delta_eq_difference nilpotency_transfer_2 sum_bounded_by_next_growth conn core_derives_rank_bound p1 (h.mono (by norm_num) le_rfl)

theorem scaled_eval_eq_normalized {g M : ℕ} (τ : triplet_structure g) (c : separating_model_data g M) (z : Fin g → ℂ) :
    theta_series_lie_algebra.height_bounds_and_theta_series_approximation.poly_size_bound M τ c z = theta_series_lie_algebra.B.witt_vector_iterated_verschiebung τ (fun i => ((c i : ℕ) : ℝ) / M) z := by
  refine tsum_congr fun n => ?_
  have ha : (fun j => -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = -theta_series_lie_algebra.B.embed_inr_to_complex fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [theta_series_lie_algebra.B.embed_inr_to_complex]
  have hb : (fun j => ((((c (.inl j) : ℕ) : ℚ) / M : ℚ) : ℂ)) = theta_series_lie_algebra.B.main_result_step_two fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [theta_series_lie_algebra.B.main_result_step_two]
  have hu : (fun j => (n j : ℂ) + -((((c (.inr j) : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      theta_series_lie_algebra.B.int_to_complex_vec n - theta_series_lie_algebra.B.embed_inr_to_complex fun i => ((c i : ℕ) : ℝ) / M := by
    funext j; simp [theta_series_lie_algebra.B.embed_inr_to_complex, theta_series_lie_algebra.B.int_to_complex_vec, sub_eq_add_neg]
  simp only []
  rw [hu, ha, hb, theta_series_lie_algebra.B.theta_summand_theta_series_quadratic_forms, neg_dotProduct]
  congr 1; ring

open matrix_quadratic_form_bounds.extended_scheme_height_properties bounded_height_framework.gaussian_theta_transformations MvPolynomial in
theorem hilbert_irreducibility_auxiliary {g M : ℕ} (hM : 0 < M) (hd : n_aux_definition g ∣ M) (f : Option (good_uniformization_hypotheses.finset_inr_univ g) → separating_model_data g M) (c : Fin (g + 2) → separating_model_data g M) :
    ∃ P : MvPolynomial (Option (good_uniformization_hypotheses.finset_inr_univ g) ⊕ Fin (g + 2)) ℤ, P ≠ 0 ∧ linear_recurrence_and_polynomial_bounds.integer_matrix_properties P (rel g M) (2 ^ rel g M) ∧
      ∀ τ ∈ symm_implies g, ∀ (z : Fin g → ℂ) (s s' : ℂ),
        aeval (Sum.elim (fun i => s * rational_theta_series M τ (f i)) fun j => s' * theta_series_lie_algebra.height_bounds_and_theta_series_approximation.poly_size_bound M τ (c j) z) P = 0 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨P, p0, pb, predicate_from_base_condition⟩ := (additive_to_multiplicative_transfer_data.divisibility_via_slope ideal_of_low_degree_polys hM hd).2.2.2 (fun i => prod_pow_units (f i))
    fun j => prod_pow_units (c j)
  obtain ⟨R, height_zero_real, bool_flag_fin4, int_to_real_add_hom⟩ := norm_scaling_existence (n := 8 * M ^ 2) (by positivity) p0 (mv_poly_degree_bound_from_condition pb)
    (fun o => (alternating_bilinear_form_siegel_parabolic_covering (Sum.elim f c o))⁻¹) fun o => by rw [inv_pow, exp_power_identity, inv_one]
  refine ⟨R, height_zero_real, bool_flag_fin4, fun τ hτ z s s' => int_to_real_add_hom _ ?_⟩
  refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (predicate_from_base_condition ((s, s'), τ, z) hτ)
  rcases o with i | j
  · have := frame_nonzero (f i)
    simp only [Sum.elim_inl, coefficient_sum_formula]; field_simp
  · have := frame_nonzero (c j)
    simp only [Sum.elim_inr, scaled_eval_eq_normalized, theta_series_lie_algebra.B.theta_function_scaling]; field_simp

theorem euler_function_upper_bounds {R g D : ℕ} (hR : growth_param_conditions R) (hg : g ≤ R) (hD : D ≤ R) : number_field_height_bounds.genus_discriminant_bound g D ≤ E 1 R ∧ number_field_height_bounds.exponential_growth_factor g D ≤ E 1 R := by
  unfold number_field_height_bounds.genus_discriminant_bound number_field_height_bounds.exponential_growth_factor
  refine ⟨le_one_of_le_enum hR ?_, le_one_of_le_enum hR ?_⟩
  all_goals repeat' first | exact Le.le_of_le_R (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.le_factorial | apply Le.max | apply Le.sub_2 | apply Le_div_right) | exact Le.rational_num_bound

theorem main_conclusion_under_bijection_hypotheses (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (nilpotency_transfer_2 : good_uniformization_hypotheses.lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2) (sum_bounded_by_next_growth : good_uniformization_hypotheses.irreducible_triple_structure) (conn : good_uniformization_hypotheses.jacobian_criterion_2) (core_derives_rank_bound : good_uniformization_hypotheses.main_rank_bound_statement)
    (p1 : linear_recurrence_and_polynomial_bounds.poly_q) (hq : ∀ g M, 0 < M → ∀ T, T ∈ all_valid_partitions_finset g M ↔ number_theoretic_transfer.covering_set_property T) (modular_form_norm_estimates : combined_conditions_hold_approximation_growth_bounds) (eqn : main_estimate_from_conditions) (ht : large_radius_conclusion) : main_prop_statement_good_triples_height := by
  intro g M h
  obtain ⟨hR, dvd_map, h_growth_lower⟩ := euler_bound_shifted h
  have hg : g ≤ g + 65536 := Nat.le_add_right _ _
  have hM := h.1
  generalize g + 65536 = R at hR dvd_map h_growth_lower hg
  have h_mu_property := euler_bound_to_target_conclusion l1 choice_q_H_pi_bound delta_eq_difference nilpotency_transfer_2 sum_bounded_by_next_growth conn core_derives_rank_bound p1 hM hR hg (fun a h0 l => dvd_map a h0 (up l)) ((up le_rfl).trans h_growth_lower)
  have bM : growth_param_conditions M := (hR.E 6).mono h_growth_lower
  have ceil_ratio_k : g ≤ M := (le_R_implies_le_E 6 hg).trans h_growth_lower
  obtain ⟨e1, -⟩ := modular_form_norm_estimates g M _ h_mu_property
  have lv : number_theoretic_transfer.OpSubgroupStructure g M := ⟨dvd_trans ⟨4, rfl⟩ h_mu_property.dvd, ⟨_, h_mu_property.compatible_structure_canonical_family, hq g M hM⟩, h_mu_property.p_adic_main_theorem, _, e1⟩
  have e2 := eqn g M _ h_mu_property lv
  rw [E_add_cancel] at e1 e2
  have lam_eq : ∀ k, 50 ≤ k → full_hypothesis_bundle_approximation_growth_bounds g M (E k M) := fun k hk =>
    ⟨h_mu_property.mono (E_mono_left (by omega) M), e1.mono (E_mono_left hk M), e2.mono (E_mono_left (by omega) M)⟩
  have h1 := ht g M _ lv (lam_eq 55 (by norm_num))
  rw [E_add_cancel] at h1
  have r1 := eight_times_le_E1 hR hg
  obtain ⟨w_of_EE_identity, w_of_WEx_identity⟩ := euler_function_upper_bounds (D := truncated_composition_in_kernel g) (hR.E 1) (le_R_implies_le_E 1 hg) (by omega)
  rw [E_add_cancel] at w_of_EE_identity w_of_WEx_identity
  have lw := number_field_height_bounds.main_siegel_lemma (C := (E 95 M : ℕ)) (positivity_siegel_theta_bound_2 g) ((up w_of_EE_identity).trans h_growth_lower) (Nat.cast_le.2 (le_R_implies_le_E 95 ((up w_of_WEx_identity).trans h_growth_lower)))
  have pm_identity : rel g M ≤ E 95 M := up (rel_le_E4 bM ceil_ratio_k le_rfl)
  refine ⟨⟨lam_eq 95 (by norm_num), h1⟩, ⟨h_mu_property.compatible_structure_canonical_family, ⟨one_div_pos.2 (Nat.cast_pos.2 (positivity_siegel_theta_bound_2 g)), fun τ hτ =>
    (h_mu_property.red.1 τ hτ).imp fun γ h => h_mu_property.red.2.1 _ h⟩, h_mu_property.base, ⟨_, Nat.cast_pos.2 (hM.trans_le (E_geq_R_monotone_lower_bound 95 M)), lw⟩, h_mu_property.p_adic_main_theorem⟩,
    lw, fun f c => ?_⟩
  obtain ⟨P, p0, embed_to_r_vector, predicate_from_base_condition⟩ := hilbert_irreducibility_auxiliary hM (dvd_map _ (composition_n_aux_and_rel g).1 (up (le_E1_ackermann_growth_bounds_3_3 hR hg))) f c
  exact ⟨P, p0, embed_to_r_vector.mono pm_identity (pow_le_pow_right₀ one_le_two pm_identity), predicate_from_base_condition⟩

end good_triples_height.G
