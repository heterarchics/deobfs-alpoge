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

theorem E_bound_by_ackermann5 {R x : ℕ} (h : R ≤ ack 5 x) (k : ℕ) : E k R ≤ ack 5 (x + 2 * k) := by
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

theorem period_domain_main_conjecture (l1 : inverse_sq_list) (sum_type_cardinality_bound : inductive_hypothesis) (j_cusp_form_discriminant_decay : good_uniformization_hypotheses.s_unit_equation_bound) (nilpotency_transfer : good_uniformization_hypotheses.lie_subalgebra_closure_and_nilpotency_transfer_symmetric_matrix_foundation_2) (bound_on_bind_one_pow_height_bound_parameters : good_uniformization_hypotheses.approximation_hypotheses_valuation_definitions) (conn : good_uniformization_hypotheses.local_chart_construction) (core_derives_rank_bound : good_uniformization_hypotheses.main_rank_bound_statement)
    (p1 : linear_recurrence_and_polynomial_bounds.poly_q) : base_data_existence_prop := by
  intro g M hM hd
  obtain ⟨h_main_bound_3, hbase, hconj, log_height_upper_bound_height_bounds_and_monotonicity, hrel⟩ := implies_alg_closed
  obtain ⟨R, hR, hg, hA⟩ : ∃ R, growth_param_conditions R ∧ g ≤ R ∧ E 4 R ≤ ack 5 (g + 99) := ⟨65536 + g, Nat.le_add_right _ _,
    Nat.le_add_left _ _, (E_bound_by_ackermann5 (concrete_ackermann5_lower_bound g) 4).trans (ack_le_ack le_rfl (by omega))⟩
  have adjugate_times_eval : ∀ a, 0 < a → a ≤ E 4 R → a ∣ M := fun a h0 h => (Nat.dvd_factorial h0 (h.trans hA)).trans hd
  have h_matroid_closure_2 : E 4 R ≤ M := hA.trans ((Nat.self_le_factorial _).trans (Nat.le_of_dvd hM hd))
  have bM : growth_param_conditions M := (hR.E 4).mono h_matroid_closure_2
  have ceil_ratio_k : g ≤ M := (T_lower_bound_via_x 4 hg).trans h_matroid_closure_2
  have poly_f := positivity_siegel_theta_bound_2 g
  have r1 := eight_times_le_E1 hR hg
  have submodule_bound : subgroup_map g ≤ M := le_trans (by omega) ((up r1).trans h_matroid_closure_2)
  have d_a_param : ∀ n, n ≤ E 1 R → product_bound_gn g n * composite_bound_g_siegel_theta_bound g ∣ M := fun n hn => adjugate_times_eval _ (Nat.mul_pos (positivity_siegel_theta_bound_4 g n) (positivity_siegel_theta_bound_3 g))
    (up (j := 2) (E_add_cancel 1 1 R ▸ product_bound_le_E1 (hR.E 1) (T_lower_bound_via_x 1 hg) (by omega) hn))
  obtain ⟨two_le_W3_two_pow_2, box_power, commutator_N_d⟩ := hbase g (subgroup_map g) M poly_f hM ((dvd_mul_right _ _).trans (d_a_param _ (by omega)))
  obtain ⟨-, h_bound_le_threshold, -⟩ := hbase g (8 * subgroup_map g) M (by omega) hM ((dvd_mul_right _ _).trans (d_a_param _ r1))
  have c0 : (0 : ℝ) < 1 / subgroup_map g := by positivity
  rw [show (1 : ℝ) / ((8 * subgroup_map g : ℕ) : ℝ) = 1 / subgroup_map g / 8 by push_cast; ring] at h_bound_le_threshold
  have hL : filtration_pair g M (all_valid_partitions_finset g M) := ⟨hM, two_le_W3_two_pow_2, _, _, _, by positivity, by linarith, by positivity,
    fun τ hτ => ((h_main_bound_3 g).1 τ hτ).imp fun γ h => (h_main_bound_3 g).2 _ h, main_existence_result_matrix_quadratic_form_bounds g _ c0, h_bound_le_threshold⟩
  have s1 := (log_height_upper_bound_height_bounds_and_monotonicity g).2 M hM (adjugate_times_eval _ (log_height_upper_bound_height_bounds_and_monotonicity g).1 (le_E4 bounded_by_iterate_99_nested_size hR hg (constant_99_pow4_le_E1 hR)))
  have s2 := c_bound bounded_by_iterate_99_nested_size bM ceil_ratio_k le_rfl (constant_99_pow4_le_E1 bM)
  have field_extension_valuation_closure := (hrel g).2 M hM (adjugate_times_eval _ (hrel g).1 (up (le_E1_ackermann_growth_bounds_3_3 hR hg)))
  have existence_of_t_and_pi : rel g M ≤ E 20 M := up (rel_le_E4 bM ceil_ratio_k le_rfl)
  have e1 : decode_list_nat g (subgroup_map g) ≤ E 20 M := up (le_E1_ackermann_growth_bounds_3_2 bM ceil_ratio_k submodule_bound)
  have main_theorem_chain_2_main_implication_chains : N_combined_bound iterated_growth_bounds.size g M ≤ E 20 M := up s2.1
  have main_theorem_chain_3_main_implication_chains : N_sum_bound iterated_growth_bounds.size g ≤ E 20 M := up s2.2
  have h1 : M ≤ E 20 M := E_geq_R_monotone_lower_bound 20 M
  have h2 : M ^ (2 * g) ≤ E 20 M := up (low_le_K bM ceil_ratio_k le_rfl).2
  generalize E 20 M = b at existence_of_t_and_pi e1 main_theorem_chain_2_main_implication_chains main_theorem_chain_3_main_implication_chains h1 h2 ⊢
  generalize N_combined_bound iterated_growth_bounds.size g M = A at s1 main_theorem_chain_2_main_implication_chains
  generalize N_sum_bound iterated_growth_bounds.size g = B at s1 main_theorem_chain_3_main_implication_chains
  have e0 : (0 : ℝ) < decode_list_nat g (subgroup_map g) := Nat.cast_pos.2 (by unfold decode_list_nat; positivity)
  have e2 : (decode_list_nat g (subgroup_map g) : ℝ) ≤ b := Nat.cast_le.2 e1
  have phi_preserves_sum_condition : 1 / (b : ℝ) ≤ 1 / decode_list_nat g (subgroup_map g) := one_div_le_one_div_of_le e0 e2
  refine ⟨(up (low_le_K hR hg hg).1).trans h_matroid_closure_2, ⟨h1, h2⟩, adjugate_times_eval 64 (by norm_num) (le_trans (by norm_num) (hR.E 4)), hL,
    torus_fourier_theta_series.main_divisibility_transfer l1 sum_type_cardinality_bound (fun L h h' => ?_) (hconj g) hM (d_a_param 1 (by omega)), good_uniformization_hypotheses.property_from_finset_condition j_cusp_form_discriminant_decay nilpotency_transfer bound_on_bind_one_pow_height_bound_parameters conn core_derives_rank_bound hL,
    ⟨(h_main_bound_3 g).1, (h_main_bound_3 g).2, submodule_bound.trans h1⟩, box_power, fun τ hτ => ?_, fun τ k _ c₀ y nat_index_eq pair_two_eq_add pair_three_eq_mul => ?_, fun c => ?_,
    fun e c => ?_⟩
  · obtain ⟨nat_index_eq, pair_two_eq_add, -⟩ := hbase g 1 L one_pos h h'
    rw [Nat.cast_one, div_one] at pair_two_eq_add
    exact ⟨nat_index_eq, _, pair_two_eq_add⟩
  · obtain ⟨⟨i, nat_index_eq⟩, pair_two_eq_add, pair_three_eq_mul⟩ := commutator_N_d τ hτ
    refine ⟨⟨i, phi_preserves_sum_condition.trans nat_index_eq⟩, fun i => (pair_two_eq_add i).trans e2, fun T hT => (pair_three_eq_mul T hT).trans ?_⟩
    exact mul_le_mul e2 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right phi_preserves_sum_condition
      (Finset.sum_nonneg fun i _ => c0.le.trans (hτ.2.1 i))))) (Real.exp_pos _).le (Nat.cast_nonneg _)
  · refine (s1 τ k c₀ y nat_index_eq pair_two_eq_add pair_three_eq_mul).trans (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 main_theorem_chain_2_main_implication_chains)
      (pow_le_pow_right₀ (Nat.one_le_cast.2 Module.finrank_pos) main_theorem_chain_3_main_implication_chains) (by positivity) (Nat.cast_nonneg _)) ?_)
    exact add_nonneg zero_le_one (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k)))
  · obtain ⟨P, p0, substitution_hom, option_elim_selector⟩ := field_extension_valuation_closure.1 c
    exact ⟨P, p0, substitution_hom.mono existence_of_t_and_pi (pow_le_pow_right₀ one_le_two existence_of_t_and_pi), fun τ hτ s => option_elim_selector s τ hτ⟩
  · obtain ⟨P, p0, substitution_hom, option_elim_selector⟩ := field_extension_valuation_closure.2 e c
    have hi : Function.Injective (algebraMap ℤ ℂ) := RingHom.injective_int _
    refine ⟨MvPolynomial.map (algebraMap ℤ ℂ) P, fun h => p0 (MvPolynomial.map_injective _ hi (h.trans (map_zero _).symm)),
      le_trans ?_ ((p1 _ P _ _ substitution_hom).1.trans existence_of_t_and_pi), fun τ hτ s => ?_⟩
    · exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, gt_implies_trivial_gt, ← det_transpose]
      exact option_elim_selector s τ hτ

end approximation_growth_bounds.G
