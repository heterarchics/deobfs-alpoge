module
public import Proofs.sieve_parameter_bounds_2
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : large_params_struct s n C₀ p)

omit [NeZero p] in
theorem nested_pairing_identity {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (product_finite_type → Γ) → W.M.F}
    (hy : Eqv y) (l : ℝ≥0) {E L : product_finite_type → Γ} {Q : product_finite_type → Δ} (hu : uniform_random_variable (shifted_pair E Q)) (hL : uniform_random_variable L)
    (hi : Indep (shifted_pair E Q) L) :
    preserves_truncation L (y (fun ω => E ω - L ω) ⊞₂ l • kernel_quotient_path_construction W (shifted_pair E Q)) = meet_ladder W l y L := by
  obtain ⟨sub_zero_one, scaled_auxiliary_measure, h_split_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨uD, h_ud_exists⟩ := sub_preserves_uniform_and_independence sub_zero_one (hi.mono (indep_left E Q) (indep_self L)) (indep_self L)
  have log_scaled_ceil_bound : Indep Q (shifted_pair L E) := (hi.symm.associativity_x h_split_2).1.symm
  have linear_combination_derivatives_root_height_bounds_3 : measurable_wrt (fun ω => E ω - L ω) (shifted_pair L E) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have h_size_bound_6 : is_nonpositive_on_special_set (l • kernel_quotient_path_construction W Q) := (loc_implies_of_construction scaled_auxiliary_measure.1).smul l
  have eval_mv_poly_times_discriminant_power : stabilizer_of_coloring Q (l • kernel_quotient_path_construction W Q) := scalar_mul_preserves_vanishing (W_Z_satisfies_predicate scaled_auxiliary_measure.1) l
  have successor_x : stabilizer_of_coloring (shifted_pair L E) (y fun ω => E ω - L ω) := (hy.span_implies uD).mono linear_combination_derivatives_root_height_bounds_3
  have lift_to_zmod_p_pow : stabilizer_of_coloring (shifted_pair L E) (l • kernel_quotient_path_construction W E) := scalar_mul_preserves_vanishing ((W_Z_satisfies_predicate sub_zero_one.1).mono (indep_right L E)) l
  have sum : (fun ω => L ω + (E ω - L ω)) = E := funext fun ω => add_sub_cancel _ _
  rw [(indep_pair_map_add_and_orthogonal h_split_2).1, smul_dist_add, op_commutativity (l • kernel_quotient_path_construction W E), ← indep_mixture_commutativity log_scaled_ceil_bound h_size_bound_6 eval_mv_poly_times_discriminant_power successor_x lift_to_zmod_p_pow,
    projection_ignores_independent_summand log_scaled_ceil_bound (indep_left L E) h_size_bound_6 eval_mv_poly_times_discriminant_power (indep_add_mem successor_x lift_to_zmod_p_pow), equiv_map_expansion hy l (indep_pair_uniform hL uD h_ud_exists.symm),
    sum]

include h
omit [NeZero p] [W.IsDense] in
theorem split_preserves_weight {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : product_finite_type → ZMod q}
    {E : product_finite_type → ZMod m} {Q : product_finite_type → Fin (q / m)} (hX : Loc X) (hu : Loc (shifted_pair E Q))
    (hpr : probability_x (fun ω => lift_vec_to_O X ω ≠ lift_vec_to_O E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (kernel_quotient_path_construction W X) (kernel_quotient_path_construction W (shifted_pair E Q)) ≤ 2 * f_i s := by
  let f : ZMod m × Fin (q / m) → ℕ := fun e => e.1.val + m * e.2
  have lt : ∀ e, f e < q := fun e => show e.1.val + m * e.2 < q by
    nlinarith [e.1.val_lt, Nat.mul_le_mul_left m e.2.isLt, Nat.mul_div_le q m]
  have u : ∀ e, f e / m = e.2 ∧ f e % m = e.1.val := fun e =>
    (Nat.div_mod_unique (NeZero.pos m)).2 ⟨rfl, e.1.val_lt⟩
  have inj : Function.Injective f := fun e e' h => Prod.ext
    (ZMod.val_injective m (by rw [← (u e).2, h, (u e').2]))
    (Fin.ext (by rw [← (u e).1, h, (u e').1]))
  let Z : product_finite_type → ZMod q := fun ω => (f (shifted_pair E Q ω) : ZMod q)
  have T_r_injective : kernel_quotient_path_construction W (shifted_pair E Q) = kernel_quotient_path_construction W Z := by
    refine W_eq_of_mutual_equiv (fun ω ω' e => inj ?_) (fun ω ω' e => by simp only [Z, e])
    rw [← Nat.mod_eq_of_lt (lt _), ← Nat.mod_eq_of_lt (lt (shifted_pair E Q ω'))]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).1 e
  have card : ∀ Y : product_finite_type → ZMod q, (Set.range Y).ncard ≤ q := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  rw [T_r_injective]
  refine exists_close_point_with_property (by linarith [h.U36_one_plus_U_bound]) hX (hu.comp fun e => (f e : ZMod q)) (card X) (card Z) hq
    ((entropy_monotone_in_event fun ω kernel_nonzero_2 heq => kernel_nonzero_2 ?_).trans hpr)
  rw [← zmod_lift_roundtrip_sieve_projection_bounds X ω, heq]; simp [Z, f, lift_vec_to_O]

theorem existence_of_good_E {T : flat_sequence W n s.lam s.sc_v_eq_inv_log_j_sq} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q]
    (hq : Real.log q ≤ s.J) (h_pow_bound_8 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (h_one_le_rho_2 : ρ ≤ s.lam)
    {X' : product_finite_type → ZMod q} {V : product_finite_type → ℤ} (hX : uniform_random_variable X') (hi : Indep X' V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) (integrality_iff_real_cast : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : product_finite_type → ZMod (p ^ n)}
    (h_exists_19 : uniform_random_variable X₀)
    (h_equivariant_approx : probability_x (fun ω => X₀ ω ≠ slice_by_fixed_q _ (lift_vec_to_O X') ω) ≤ 2 * s.J⁻¹ ^ 5) (hv_exists : uniform_random_variable L₀)
    (h_l0_exists : probability_x (fun ω => L₀ ω ≠ slice_by_fixed_q _ V ω) ≤ 2 * s.J⁻¹ ^ 5) :
    ∃ E₀, zmod_equidistribution_main s E₀ (lift_vec_to_O X') ∧ ∀ E, zmod_equidistribution_main s E V →
      dist (preserves_truncation V (ρ • T.q j E₀ ⊞₂ s.lam_eq • kernel_quotient_path_construction W (shift_label X' V))) (s.lam_eq • T.G (j + 1) E) ≤
        √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨h_indep_19, h_independence⟩ := zmod_scaled_shift_preserves_uniform_and_independence hX hi (indep_self V)
  have perm_invariant_family_pointwise : measurable_wrt (slice_by_fixed_q (p ^ n) V) V := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  obtain ⟨L, h_basis_ext_2, equidistributed_sequence, graph_subalgebra⟩ := exists_uniform_disagreeing h_independence.symm perm_invariant_family_pointwise hv_exists
  obtain ⟨E, Q, h_split_prop, h_split_2, pS⟩ := decompose_finsupp_low_high hle h_indep_19 equidistributed_sequence.symm
  have shifted_pair_indep_4 : Indep (shifted_pair E Q) V := h_split_2.mono (indep_self _) (indep_right L V)
  have sub_zero_one := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_split_prop).1
  obtain ⟨h_action_data_2, -⟩ := sub_preserves_uniform_and_independence sub_zero_one (shifted_pair_indep_4.mono (indep_left E Q) (indep_self V)) perm_invariant_family_pointwise
  obtain ⟨uD, -⟩ := sub_preserves_uniform_and_independence sub_zero_one (h_split_2.mono (indep_left E Q) (indep_left L V)) (indep_self L)
  obtain ⟨p₄, h4⟩ := h.per_vertex_budget 3; obtain ⟨p₅, h5⟩ := h.per_vertex_budget 4
  have left_kernel_of_one_minus_eps := h.sieve_J_at_least_two; have hl := h.log_card_zmod_pow_le_J_sieve_parameter_estimates_3
  have prob_neq_bound : probability_x (fun ω => lift_vec_to_O (shift_label X' V) ω ≠ lift_vec_to_O E ω + ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 5 :=
    pS.trans (by push_cast; exact h_pow_bound_8)
  have z : (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  refine ⟨fun ω => E ω - slice_by_fixed_q (p ^ n) V ω, ⟨h_action_data_2, (measure_subadditivity_union prob_neq_bound ((exceptional_set_degree_bound hX hi hm).trans integrality_iff_real_cast)
    fun ω e₁ e₂ => not_not.2 ?_).trans (by linarith)⟩, fun poly_map span_eps_eq_span_h => ?_⟩
  · have e : lift_vec_to_O E ω = lift_vec_to_O X' ω + V ω - ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ) := by
      linarith [not_not.1 e₁, not_not.1 e₂]
    show E ω - ((V ω : ℤ) : ZMod (p ^ n)) = ((lift_vec_to_O X' ω : ℤ) : ZMod (p ^ n))
    rw [← zmod_lift_roundtrip_sieve_projection_bounds E ω, e]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, z, zero_mul, sub_zero,
      add_sub_cancel_right]
  have hy : Eqv fun E' => ρ • T.q j E' := equivariant_smul_preserves_equivariance (T.h_eqv_measurable j hj).eqv ρ
  have h_stabilizer_fixed_3 : stabilizer_of_coloring (shifted_pair E Q) (s.lam_eq • kernel_quotient_path_construction W (shifted_pair E Q)) := scalar_mul_preserves_vanishing (W_Z_satisfies_predicate h_split_prop.1) _
  have linear_combination_derivatives_root_height_bounds_3 : measurable_wrt (fun ω => E ω - L ω) (shifted_pair (shifted_pair E Q) L) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have f₀ : measurable_wrt (fun ω => E ω - slice_by_fixed_q (p ^ n) V ω) (shifted_pair (shifted_pair E Q) (slice_by_fixed_q (p ^ n) V)) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have triple_y_one_one_y_inv := indep_add_mem (equivariant_smul_measurable (T.h_eqv_measurable j hj).eqv uD linear_combination_derivatives_root_height_bounds_3 ρ) (h_stabilizer_fixed_3.mono (indep_left _ L))
  have h_pred_closed := indep_add_mem (equivariant_smul_measurable (T.h_eqv_measurable j hj).eqv h_action_data_2 f₀ ρ)
    (h_stabilizer_fixed_3.mono (indep_left _ (slice_by_fixed_q (p ^ n) V)))
  have h_measurable_shifted : measurable_wrt (slice_by_fixed_q (p ^ n) V) (shifted_pair L V) := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  have d₂ : dist (preserves_truncation V (ρ • T.q j (fun ω => E ω - slice_by_fixed_q (p ^ n) V ω) ⊞₂ s.lam_eq • kernel_quotient_path_construction W (shifted_pair E Q)))
      (meet_ladder W s.lam_eq (fun E' => ρ • T.q j E') L) ≤ ρ * (2 * 0 + 4 * epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam * f_i s) := by
    rw [← nested_pairing_identity hy s.lam_eq h_split_prop h_basis_ext_2 (h_split_2.mono (indep_self _) (indep_left L V)), independent_conditional_expectation_coincides shifted_pair_indep_4 perm_invariant_family_pointwise h_pred_closed,
      ← independent_conditional_expectation_coincides h_split_2 h_measurable_shifted h_pred_closed, ← independent_conditional_expectation_coincides h_split_2 (indep_left L V) triple_y_one_one_y_inv]
    refine (conditional_expectation_is_contraction _ _ _).trans ((add_left_lipschitz _ _ _).trans_eq (normed_smul_metric_space.dist_smul_nnreal _ _ _) |>.trans
      (mul_le_mul_of_nonneg_left
        (Z_satisfies_relation left_kernel_of_one_minus_eps hl (T.h_eqv_measurable j hj).eqv (phi_app_le_iff.1 (T.q_satisfies_weight_condition j hj)) h_action_data_2 uD ?_) ρ.2))
    exact (entropy_monotone_in_event fun ω hA hB => hA (by rw [hB])).trans (graph_subalgebra.trans (by linarith))
  have d₃ : dist (meet_ladder W s.lam_eq (fun E' => ρ • T.q j E') L) (s.lam_eq • T.G (j + 1) L) ≤
      √(s.lam ^ 2 / ρ) := (le_abs_self _).trans (Real.abs_le_sqrt (T.h_nonpositive_field j hj ρ hρ L h_basis_ext_2).2)
  have h_prob_diff : probability_x (fun ω => L ω ≠ poly_map ω) ≤ s.J⁻¹ ^ 3 := (measure_subadditivity_union graph_subalgebra span_eps_eq_span_h.2
    fun ω e e' ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith)
  have h_dvd_trans := (normed_smul_metric_space.dist_smul_nnreal s.lam_eq (T.G (j + 1) L) (T.G (j + 1) poly_map)).trans_le
    (mul_le_mul_of_nonneg_left
      (Z_satisfies_relation left_kernel_of_one_minus_eps hl (T.G_satisfies_property (j + 1) hj).eqv (le_implies_zero_bound (T.g_monotone_in_gamma_and_level (j + 1) hj)) h_basis_ext_2 span_eps_eq_span_h.1 h_prob_diff) s.lam_eq.2)
  have eta_l_sq_nonneg := split_preserves_weight (W := W) h hq h_indep_19.1 h_split_prop.1 (prob_neq_bound.trans (by linarith))
  have hl₂ : 2 ≤ s.lam := by linarith [h.group_order_times_T_power_bound, h.t_lower_bound]
  have h_mem_cast : (s.lam_eq : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have ht := h.t_lower_bound; unfold Sc.t at ht
  have he : s.sc_v_eq_inv_log_j_sq ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hhi : (epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam : ℝ) ≤ 2 * s.lam := by
    rw [epsilon_bound_v2, Real.coe_toNNReal', entropy_decomposition_determinant.probabilistic_independence_bounds.hi_expand]; exact max_le (by nlinarith) (by linarith)
  have k₀ := entropy_bound_nonneg s
  have B : s.lam * f_i s ≤ 32⁻¹ := by nlinarith [h.tau_coefficient_quadratic_bound, mul_nonneg (by linarith : 0 ≤ s.lam) k₀]
  have C : (ρ : ℝ) * epsilon_bound_v2 s.sc_v_eq_inv_log_j_sq s.lam * f_i s ≤ s.lam * (2 * s.lam) * f_i s :=
    mul_le_mul_of_nonneg_right (mul_le_mul h_one_le_rho_2 hhi (by positivity) (by linarith)) k₀
  refine ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((conditional_expectation_is_contraction V _ _).trans ((binary_op_lipschitz_left _ _ _).trans_eq
      (normed_smul_metric_space.dist_smul_nnreal _ _ _))) d₂) d₃)) h_dvd_trans)).trans ?_
  have e₁ := mul_le_mul_of_nonneg_left eta_l_sq_nonneg (by linarith : (0 : ℝ) ≤ s.lam)
  rw [h_mem_cast, NNReal.coe_one]
  linarith [h.tau_coefficient_quadratic_bound]

theorem extend_by_finite_type {x x' : (product_finite_type → ZMod (p ^ n)) → W.M.F} {X Y : product_finite_type → ℤ} {Q : ℤ} {E' L₀ : product_finite_type → ZMod (p ^ n)}
    (hx : eqv_and_measurable_structure x) (hx' : eqv_and_measurable_structure x') (le : Le x (kernel_quotient_path_construction W)) (hv_exists : uniform_random_variable L₀)
    (h_l0_exists : probability_x (fun ω => L₀ ω ≠ slice_by_fixed_q _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_indep_surj : uniform_random_variable E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_extend_finite : probability_x (fun ω => E' ω ≠ slice_by_fixed_q _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, uniform_random_variable (shifted_pair E₁ E₂) ∧ probability_x (fun ω => E₁ ω ≠ slice_by_fixed_q _ X ω ∨ E₂ ω ≠ slice_by_fixed_q _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, zmod_equidistribution_main s E (fun ω => X ω + Q * Y ω) →
        dist (preserves_truncation (fun ω => X ω + Q * Y ω) (x (span_scaled_element E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * f_i s := by
  obtain ⟨p₄, h4⟩ := h.per_vertex_budget 3; obtain ⟨p₅, h5⟩ := h.per_vertex_budget 4
  have left_kernel_of_one_minus_eps := h.sieve_J_at_least_two; have hl := h.log_card_zmod_pow_le_J_sieve_parameter_estimates_3
  have element_of_S_j : measurable_wrt (slice_by_fixed_q (p ^ n) fun ω => X ω + Q * Y ω) fun ω => X ω + Q * Y ω := by main_implication_chain_3_holds_equivalence_block_matrix_properti
  obtain ⟨L, h_basis_ext_2, h_equidistributed_seq, graph_subalgebra⟩ := exists_uniform_disagreeing hi.symm element_of_S_j hv_exists
  obtain ⟨h_equidistributed_exists, h_disagreement_min⟩ := sub_preserves_uniform_and_independence h_basis_ext_2 (h_equidistributed_seq.mono (indep_left _ _) (indep_self _))
    (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) (by main_implication_chain_3_holds_equivalence_block_matrix_properti)
  have h_graph_subalg := graph_subalgebra.trans h_l0_exists
  refine ⟨fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω, E', indep_pair_uniform h_equidistributed_exists h_indep_surj h_disagreement_min,
    (measure_subadditivity_union h_graph_subalg h_extend_finite fun ω e₁ e₂ => ?_).trans (by linarith), fun E hE => ?_⟩
  · simp only [slice_by_fixed_q, not_or, not_not, ne_eq] at e₁ e₂ ⊢
    refine ⟨?_, e₂⟩; rw [e₁, e₂]; push_cast; ring
  have h_span_scaled_eq : span_scaled_element (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L :=
    funext fun ω => by simp only [span_scaled_element]; ring
  rw [h_span_scaled_eq, op_commutativity, projection_ignores_independent_summand h_equidistributed_seq.symm (indep_right L _) (hx'.apply_satisfies E' h_indep_surj) (hx'.eqv.span_implies h_indep_surj)
    ((hx.eqv.span_implies h_basis_ext_2).mono (indep_left L _))]
  have d₁ := close_to_local_projection_bound left_kernel_of_one_minus_eps hl hx.eqv (le_implies_zero_bound le) h_basis_ext_2 hi.2.1 element_of_S_j h_graph_subalg (by linarith)
  have d₂ := Z_satisfies_relation left_kernel_of_one_minus_eps hl hx.eqv (le_implies_zero_bound le) h_basis_ext_2 hE.1 ((measure_subadditivity_union h_graph_subalg hE.2
    fun ω e e' => fun ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith))
  rw [dist_comm] at d₁; simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle (preserves_truncation (fun ω => X ω + Q * Y ω) (x L)) (x L) (x E)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
