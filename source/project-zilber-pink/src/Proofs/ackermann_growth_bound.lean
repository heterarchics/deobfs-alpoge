import Proofs.bounded_by_iterate
import Proofs.divisibility_transfer
import Proofs.matrix_quadratic_bounds
import Proofs.integral_closure_valuation_subring
import Proofs.bounded_coeff_degree_bounds

set_option autoImplicit false

noncomputable section
namespace approximation_growth_bounds.G
open matrix_quadratic_form_bounds matrix_quadratic_form_bounds.N Matrix

theorem growth_bound_by_ackermann (k x : ℕ) : iterated_power_tower_bounded_height_finiteness k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, tower_succ_recurrence, pow_add]
    have h1 : 2 ^ iterated_power_tower_bounded_height_finiteness k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ iterated_power_tower_bounded_height_finiteness k x = z at h1 ⊢
    omega

theorem E_ack6_shift {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, E_succ_eq]
    refine (growth_bound_by_ackermann _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega

theorem concrete_ackermann5_lower_bound (g : ℕ) : 65536 + g ≤ ack 5 (g + 14) := by
  refine le_trans ?_ (ack_le_ack (show 3 ≤ 5 by norm_num) le_rfl)
  have h3 := g.lt_two_pow_self
  rw [ack_three, add_assoc, pow_add]
  generalize 2 ^ g = y at h3 ⊢
  omega

theorem period_domain_main_conjecture (l1 : inverse_sq_list) (choice_q_H_pi_bound : symplectic_action_axiom) (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (nilpotency_transfer_2 : good_uniformization_hypotheses.lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2) (sum_bounded_by_next_growth : good_uniformization_hypotheses.irreducible_triple_structure) (conn : good_uniformization_hypotheses.jacobian_criterion_2) (core_derives_rank_bound : good_uniformization_hypotheses.main_rank_bound_statement)
    (p1 : linear_recurrence_and_polynomial_bounds.poly_q) : base_data_existence_prop := by
  intro g M hM hd
  obtain ⟨h_main_bound_2, hbase, hconj, log_height_upper_bound_height_bounds_and_monotonicity, hrel⟩ := root_map_closed_map
  obtain ⟨R, hR, hg, hA⟩ : ∃ R, growth_param_conditions R ∧ g ≤ R ∧ E 4 R ≤ ack 5 (g + 99) := ⟨65536 + g, Nat.le_add_right _ _,
    Nat.le_add_left _ _, (E_ack6_shift (concrete_ackermann5_lower_bound g) 4).trans (ack_le_ack le_rfl (by omega))⟩
  have dvd_map : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M := fun a h0 h => (Nat.dvd_factorial h0 (h.trans hA)).trans hd
  have h_matroid_closure_2 : E 4 R ≤ M := hA.trans ((Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd))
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

end approximation_growth_bounds.G
