module

public import Proofs.sieve_parameter_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : large_params_struct s n C₀ p)

omit [NeZero p] in
theorem bilinear_identity {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (product_finite_type → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : product_finite_type → Γ} {Q : product_finite_type → Δ} (hu : uniform_random_variable (computable_pair_computable_function_closure_5_2 E Q)) (hL : uniform_random_variable L) (hi : Indep (computable_pair_computable_function_closure_5_2 E Q) L) :
    proj_onto_config_range L (y (fun ω => E ω - L ω) ⊞₂ l • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 E Q)) = closed_under W l y L := by
  obtain ⟨sub_zero_one, scaled_auxiliary_measure, h_split_2⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hu
  have log_scaled_ceil_bound : Indep Q (computable_pair_computable_function_closure_5_2 E L) := (indep_join_swap hi.symm h_split_2).mono (measurable_self _) (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  obtain ⟨uD, total_index_bound⟩ := neg_shift_preserves_independence sub_zero_one (indep_trans_left hi (relation_left_projection _ _)) (measurable_self L)
  have successor_x : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E L) (y fun ω => E ω - L ω) := (hy.holds_operator_norm_indicator_properties uD).mono (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have lift_to_zmod_p_pow : stabilizer_of_fixed_point (computable_pair_computable_function_closure_5_2 E L) (l • kernel_quotient_path_construction W E) := scaled_element_satisfies_predicate gaussian_measure_finite_type_equivalence sub_zero_one (relation_left_projection _ _) l
  have h_size_bound_7 := (loc_implies_of_map (W := W) scaled_auxiliary_measure.1).smul l
  have eval_mv_poly_times_discriminant_power : stabilizer_of_fixed_point Q (l • kernel_quotient_path_construction W Q) := cond_set_closed_smul (satisfies_probabilistic_independence_bounds_2 scaled_auxiliary_measure.1) l
  rw [(independent_gaussian_additivity h_split_2).1, smul_sup_x, add2_comm (l • kernel_quotient_path_construction W E), ← indep_addition_commute log_scaled_ceil_bound h_size_bound_7 eval_mv_poly_times_discriminant_power successor_x lift_to_zmod_p_pow,
    proj_add_independent_right log_scaled_ceil_bound (relation_right_projection _ _) h_size_bound_7 eval_mv_poly_times_discriminant_power (cond_set_closed_add successor_x lift_to_zmod_p_pow), equals_shift hy l (indep_pair_join_finite hL uD total_index_bound.symm)]
  simp

include h
omit [NeZero p] [W.IsDense] in
theorem measure_split_zero_proj {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : product_finite_type → ZMod q} {E : product_finite_type → ZMod m}
    {Q : product_finite_type → Fin (q / m)} (hX : Loc X) (hu : Loc (computable_pair_computable_function_closure_5_2 E Q))
    (hpr : probability_x (fun ω => zmod_to_int_lift X ω ≠ zmod_to_int_lift E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (kernel_quotient_path_construction W X) (kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 E Q)) ≤ 2 * sum_lo_sq_times s := by
  have back : measurable_wrt (computable_pair_computable_function_closure_5_2 E Q) fun ω => zmod_to_int_lift E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have exponential_bound_k_bounded_field_degree_framework : E ω = E ω' := by simpa [int_lift_rounds_back_mod_q] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [zmod_to_int_lift, exponential_bound_k_bounded_field_degree_framework, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext exponential_bound_k_bounded_field_degree_framework (Fin.ext e)
  have sieve_transfer_to_X : measurable_wrt (fun ω => zmod_to_int_lift E ω + m * (Q ω : ℕ)) (computable_pair_computable_function_closure_5_2 E Q) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : product_finite_type → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [invariant_under_mutual_refinement (measurable_wrt_mod_reduction X) (by main_implication_chain_3_holds_equivalence_block_matrix_properti : measurable_wrt (zmod_to_int_lift X) X), invariant_under_mutual_refinement back sieve_transfer_to_X]
  refine dist_localized_maps_bound h.J_at_least_two (hX.pair_is_dependent (by main_implication_chain_3_holds_equivalence_block_matrix_properti)) (hu.pair_is_dependent sieve_transfer_to_X) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (computable_pair_computable_function_closure_5_2 E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m

theorem step_2a5_reduction {T : bounded_computable_fn W n s.lam s.inv_sq} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (h_pow_bound_4 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (h_one_le_rho : ρ ≤ s.lam)
    {X' : product_finite_type → ZMod q} {V : product_finite_type → ℤ} (hX : uniform_random_variable X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (integrality_iff_real_cast : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : product_finite_type → ZMod (p ^ n)} (h_exists_19 : uniform_random_variable X₀)
    (h_equivariant_approx : probability_x (fun ω => X₀ ω ≠ int_to_zmod_reduction _ (zmod_to_int_lift X') ω) ≤ 2 * s.J⁻¹ ^ 5) (hv_exists : uniform_random_variable L₀)
    (h_l0_exists : probability_x (fun ω => L₀ ω ≠ int_to_zmod_reduction _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, zmod_equidistribution_main s E₀ (zmod_to_int_lift X') ∧ ∀ E, zmod_equidistribution_main s E V →
      dist (proj_onto_config_range V (ρ • T.q j E₀ ⊞₂ s.s_eq_lam • kernel_quotient_path_construction W (shift_label X' V))) (s.s_eq_lam • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨hypotheses_implication_chain, main_theorem_chain_3_main_implication_chains⟩ := h.per_vertex_budget 4
  obtain ⟨per_vertex_budget_2, main_theorem_chain_2_main_implication_chains⟩ := h.per_vertex_budget 3
  obtain ⟨L, h_basis_ext_2, iL, place_ideal⟩ := exists_equidistributed_sequence_minimizing_disagreement (V := int_to_zmod_reduction (p ^ n) V) hi.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properti) hv_exists
  obtain ⟨E₀, h_action_data, h_disagreement_bound, h_prob_neq_bound⟩ := exists_equidistributed_sequence_minimizing_disagreement (V := int_to_zmod_reduction (p ^ n) (zmod_to_int_lift X')) iL.symm (by main_implication_chain_3_holds_equivalence_block_matrix_properti) h_exists_19
  replace place_ideal := place_ideal.trans h_l0_exists
  replace h_prob_neq_bound := h_prob_neq_bound.trans h_equivariant_approx
  refine ⟨E₀, ⟨h_action_data, h_prob_neq_bound.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨h_val_eq_one, ring_homomorphism_composition_special_vectors_and_weights⟩ := mod_shift_preserves_independence hX iL.symm (relation_right_projection _ _)
  obtain ⟨E'', Q, h_split_prop, h_split_2, split⟩ := exists_of_x hle h_val_eq_one ring_homomorphism_composition_special_vectors_and_weights
  replace split := split.trans (by exact_mod_cast h_pow_bound_4)
  have wrap := (small_v_discrepancy_bound hX hi hm).trans integrality_iff_real_cast
  have h_bound_71 := (indep_pair_iff_probabilistic_independence_bounds_2.1 h_split_prop).1
  have uD := (neg_shift_preserves_independence h_bound_71 (h_split_2.mono (relation_left_projection _ _) (relation_left_projection _ _)) (measurable_self L)).1
  have polynomial_seventh_power_bound : probability_x (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (prob_union_bound_modular_update_probability_2 (outer_measure_union_bound_sieve_projection_bounds_2 h_prob_neq_bound place_ideal) (outer_measure_union_bound_sieve_projection_bounds_2 split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, int_to_zmod_reduction] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, int_lift_rounds_back_mod_q] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have Z_equiv := T.h_eqv_measurable j hj
  have dq := of_target h.J_at_least_two h.log_card_zmod_p_pow_n_le_J Z_equiv.eqv (instance_size_le_iff.1 (T.q_satisfies_indexed_norm_entropy_fiber_3 j hj)) h_action_data uD polynomial_seventh_power_bound
  have vec_val_fin_to_nat_valued := measure_split_zero_proj (W := W) h hq h_val_eq_one.1 h_split_prop.1 (split.trans (by linarith))
  have cone_membership_divisibility := of_target h.J_at_least_two h.log_card_zmod_p_pow_n_le_J (T.S_G_is (j + 1) hj).eqv (le_relation_trivial_bound (T.g_monotone_in_gamma (j + 1) hj)) h_basis_ext_2 hE.1
    ((prob_union_bound_modular_update_probability_2 place_ideal hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := ρ • T.q j E₀ ⊞₂ s.s_eq_lam • kernel_quotient_path_construction W (shift_label X' V) with hu
  set u' := ρ • T.q j (fun ω => E'' ω - L ω) ⊞₂ s.s_eq_lam • kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 E'' Q) with hu'
  have e₁ : proj_onto_config_range (computable_pair_computable_function_closure_5_2 L V) u = proj_onto_config_range V u := projection_independent_of_choice h_disagreement_bound (relation_right_projection _ _)
    (cond_set_closed_add (scaled_element_satisfies_predicate Z_equiv.eqv h_action_data (by main_implication_chain_3_holds_equivalence_block_matrix_properti) ρ) (scaled_element_satisfies_predicate gaussian_measure_finite_type_equivalence h_val_eq_one (by main_implication_chain_3_holds_equivalence_block_matrix_properti) _))
  have e₂ : proj_onto_config_range (computable_pair_computable_function_closure_5_2 L V) u' = proj_onto_config_range L u' := projection_independent_of_choice h_split_2 (relation_left_projection _ _)
    (cond_set_closed_add (scaled_element_satisfies_predicate Z_equiv.eqv uD (by main_implication_chain_3_holds_equivalence_block_matrix_properti) ρ) (scaled_element_satisfies_predicate gaussian_measure_finite_type_equivalence h_split_prop (relation_left_projection _ _) _))
  have e₃ : proj_onto_config_range L u' = closed_under W s.s_eq_lam (fun E' => ρ • T.q j E') L :=
    bilinear_identity (equivalence_preserved_under_scaling Z_equiv.eqv ρ) s.s_eq_lam h_split_prop h_basis_ext_2 (indep_trans_right h_split_2 (relation_left_projection _ _))
  have conjecture_main := Real.le_sqrt_of_sq_le (T.h_nonpositive_field j hj ρ hρ L h_basis_ext_2).2
  have dist_bound : dist u u' ≤ 2 := by
    refine (shift_isometry _ _ _ _).trans ?_
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, h.equals_lam]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * sum_lo_sq_times s) := by
      refine mul_le_mul h_one_le_rho (dq.trans ?_) dist_nonneg h.sieve_lambda_positive.le
      have := h.ceiling_of_times_lam.2
      have := entropy_bound_nonneg s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left vec_val_fin_to_nat_valued h.sieve_lambda_positive.le
    nlinarith [h.tau_coefficient_quadratic_bound, h.rho_times_defect_at_most_one (ϱ := s.lam) (by linarith [h.sieve_lambda_positive]), entropy_bound_nonneg s, h.sieve_lambda_positive]
  have h_dist_le_one : dist (s.s_eq_lam • T.G (j + 1) L) (s.s_eq_lam • T.G (j + 1) E) ≤ 1 := by
    rw [normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, h.equals_lam]
    refine (mul_le_mul_of_nonneg_left cone_membership_divisibility h.sieve_lambda_positive.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.rho_times_defect_at_most_one (ϱ := s.lam) (by linarith [h.sieve_lambda_positive])
  have realized_L_lipschitz := (projection_lipschitz_sieve_projection_bounds (computable_pair_computable_function_closure_5_2 L V) u u').trans dist_bound
  rw [e₁, e₂, e₃] at realized_L_lipschitz
  linarith [dist_triangle4 (proj_onto_config_range V u) (closed_under W s.s_eq_lam (fun E' => ρ • T.q j E') L) (s.s_eq_lam • T.G (j + 1) L)
    (s.s_eq_lam • T.G (j + 1) E), show dist (closed_under W s.s_eq_lam (fun E' => ρ • T.q j E') L) (s.s_eq_lam • T.G (j + 1) L) ≤ _ from conjecture_main]

theorem extend_by_finite_type {x x' : (product_finite_type → ZMod (p ^ n)) → W.M.F} {X Y : product_finite_type → ℤ} {Q : ℤ} {E' L₀ : product_finite_type → ZMod (p ^ n)} (hx : eqv_and_measurable_structure x)
    (hx' : eqv_and_measurable_structure x') (le : Le x (kernel_quotient_path_construction W)) (hv_exists : uniform_random_variable L₀)
    (h_l0_exists : probability_x (fun ω => L₀ ω ≠ int_to_zmod_reduction _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_indep_surj : uniform_random_variable E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_extend_finite : probability_x (fun ω => E' ω ≠ int_to_zmod_reduction _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) ∧ probability_x (fun ω => E₁ ω ≠ int_to_zmod_reduction _ X ω ∨ E₂ ω ≠ int_to_zmod_reduction _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, zmod_equidistribution_main s E (fun ω => X ω + Q * Y ω) →
        dist (proj_onto_config_range (fun ω => X ω + Q * Y ω) (x (span_scaled_element E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * sum_lo_sq_times s := by
  obtain ⟨hypotheses_implication_chain, main_theorem_chain_3_main_implication_chains⟩ := h.per_vertex_budget 4
  obtain ⟨per_vertex_budget_2, main_theorem_chain_2_main_implication_chains⟩ := h.per_vertex_budget 3
  set V := fun ω => X ω + Q * Y ω with hV
  have perm_invariant_family_pointwise : measurable_wrt (int_to_zmod_reduction (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, h_basis_ext_2, iL, place_ideal⟩ := exists_equidistributed_sequence_minimizing_disagreement hi.symm perm_invariant_family_pointwise hv_exists
  replace place_ideal := place_ideal.trans h_l0_exists
  obtain ⟨u₁, i₁⟩ := neg_shift_preserves_independence (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) h_basis_ext_2 (indep_trans_left iL (relation_left_projection _ _))
    (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  refine ⟨_, E', indep_pair_join_finite u₁ h_indep_surj i₁, ?_, fun E hE => ?_⟩
  · refine (prob_union_bound_modular_update_probability_2 place_ideal h_extend_finite fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, int_to_zmod_reduction, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show span_scaled_element (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [span_scaled_element], add2_comm,
    proj_add_independent_right iL.symm (relation_right_projection _ _) (hx'.phi_satisfies_property _ h_indep_surj) (hx'.eqv.holds_operator_norm_indicator_properties h_indep_surj) ((hx.eqv.holds_operator_norm_indicator_properties h_basis_ext_2).mono (relation_left_projection _ _))]
  have d₁ := dist_x_to_projection_bound h.J_at_least_two h.log_card_zmod_p_pow_n_le_J hx.eqv (le_relation_trivial_bound le) h_basis_ext_2 hi.2.1 perm_invariant_family_pointwise place_ideal (by linarith)
  have d₂ := of_target h.J_at_least_two h.log_card_zmod_p_pow_n_le_J hx.eqv (le_relation_trivial_bound le) h_basis_ext_2 hE.1
    ((prob_union_bound_modular_update_probability_2 place_ideal hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (proj_onto_config_range V (x L)) (x E) (x L)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
