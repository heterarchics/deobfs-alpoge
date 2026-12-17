module
public import Proofs.sieve_parameter_bounds_2
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
open normed_smul_metric_space

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {s : Sc} {n C₀ : ℕ}
  (h : automorphic_data_axioms s n C₀ p)

omit [NeZero p] in
theorem nested_pairing_identity {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (saturation_set → Γ) → W.M.F}
    (hy : Eqv y) (l : ℝ≥0) {E L : saturation_set → Γ} {Q : saturation_set → Δ} (hu : proper_analytic_action_data (pair_height_add E Q)) (hL : proper_analytic_action_data L)
    (hi : Indep (pair_height_add E Q) L) :
    preserves_truncation L (y (fun ω => E ω - L ω) ⊞₂ l • gamma_condition W (pair_height_add E Q)) = meet_ladder W l y L := by
  obtain ⟨sub_zero_one, scaled_auxiliary_measure, h_split_2⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hu
  obtain ⟨uD, h_ud_exists⟩ := sub_preserves_uniform_and_independence sub_zero_one (hi.mono (array_satisfies_property_with_shift E Q) (Z_independent_of_itself L)) (Z_independent_of_itself L)
  have log_scaled_ceil_bound : Indep Q (pair_height_add L E) := (hi.symm.shift_associativity h_split_2).1.symm
  have weighted_derivative_combination : measurable_wrt (fun ω => E ω - L ω) (pair_height_add L E) := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  have h_size_bound_9 : is_nonpositive_on_special_set (l • gamma_condition W Q) := (loc_implies_of_construction scaled_auxiliary_measure.1).smul l
  have eval_mv_poly_times_discriminant_power : stabilizer_of_coloring Q (l • gamma_condition W Q) := measurable_smul_closed (W_Z_satisfies_predicate scaled_auxiliary_measure.1) l
  have successor_x : stabilizer_of_coloring (pair_height_add L E) (y fun ω => E ω - L ω) := (hy.span_implies uD).mono weighted_derivative_combination
  have lift_to_zmod_p_pow : stabilizer_of_coloring (pair_height_add L E) (l • gamma_condition W E) := measurable_smul_closed ((W_Z_satisfies_predicate sub_zero_one.1).mono (Z_satisfies_property_with_shift L E)) l
  have sum : (fun ω => L ω + (E ω - L ω)) = E := funext fun ω => add_sub_cancel _ _
  rw [(indep_pair_map_add_and_orthogonal h_split_2).1, box_equivariant, op_commutativity (l • gamma_condition W E), ← independent_free_convolution_associativity log_scaled_ceil_bound h_size_bound_9 eval_mv_poly_times_discriminant_power successor_x lift_to_zmod_p_pow,
    projection_ignores_independent_summand log_scaled_ceil_bound (array_satisfies_property_with_shift L E) h_size_bound_9 eval_mv_poly_times_discriminant_power (predicate_closed_under_addition_sieve_projection_bounds successor_x lift_to_zmod_p_pow), equiv_map_expansion hy l (lin_indep_pair_nonzero hL uD h_ud_exists.symm),
    sum]

include h
omit [NeZero p] [W.IsDense] in
theorem full_split_at_top_level {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : saturation_set → ZMod q}
    {E : saturation_set → ZMod m} {Q : saturation_set → Fin (q / m)} (hX : Loc X) (hu : Loc (pair_height_add E Q))
    (hpr : probability_x (fun ω => inv_apply_2 X ω ≠ inv_apply_2 E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (gamma_condition W X) (gamma_condition W (pair_height_add E Q)) ≤ 2 * entropy_bound_function s := by
  let f : ZMod m × Fin (q / m) → ℕ := fun e => e.1.val + m * e.2
  have lt : ∀ e, f e < q := fun e => show e.1.val + m * e.2 < q by
    nlinarith [e.1.val_lt, Nat.mul_le_mul_left m e.2.isLt, Nat.mul_div_le q m]
  have u : ∀ e, f e / m = e.2 ∧ f e % m = e.1.val := fun e =>
    (Nat.div_mod_unique (NeZero.pos m)).2 ⟨rfl, e.1.val_lt⟩
  have inj : Function.Injective f := fun e e' h => Prod.ext
    (ZMod.val_injective m (by rw [← (u e).2, h, (u e').2]))
    (Fin.ext (by rw [← (u e).1, h, (u e').1]))
  let Z : saturation_set → ZMod q := fun ω => (f (pair_height_add E Q ω) : ZMod q)
  have joint_condition_transfer : gamma_condition W (pair_height_add E Q) = gamma_condition W Z := by
    refine W_eq_of_mutual_equiv (fun ω ω' e => inj ?_) (fun ω ω' e => by simp only [Z, e])
    rw [← Nat.mod_eq_of_lt (lt _), ← Nat.mod_eq_of_lt (lt (pair_height_add E Q ω'))]
    exact (ZMod.natCast_eq_natCast_iff' _ _ q).1 e
  have card : ∀ Y : saturation_set → ZMod q, (Set.range Y).ncard ≤ q := fun Y =>
    (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [Set.ncard_univ])
  rw [joint_condition_transfer]
  refine close_local_families_distance_bound (by linarith [h.U36_one_plus_U_bound]) hX (hu.comp fun e => (f e : ZMod q)) (card X) (card Z) hq
    ((density_monotone_equidistribution_zeta_properties_3 fun ω kernel_nonzero heq => kernel_nonzero ?_).trans hpr)
  rw [← zmod_lift_roundtrip_sieve_projection_bounds X ω, heq]; simp [Z, f, inv_apply_2]

theorem step_2a5_reduction {T : flat_sequence W n s.lam s.inv_sq} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q]
    (hq : Real.log q ≤ s.J) (h_pow_bound_3 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0}
    (hρ : 1 ≤ ρ) (h_one_le_rho_2 : ρ ≤ s.lam)
    {X' : saturation_set → ZMod q} {V : saturation_set → ℤ} (hX : proper_analytic_action_data X') (hi : Indep X' V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) (integrality_iff_real_cast : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : saturation_set → ZMod (p ^ n)}
    (h_exists_26 : proper_analytic_action_data X₀)
    (h_equivariant_approx : probability_x (fun ω => X₀ ω ≠ real_span_lie _ (inv_apply_2 X') ω) ≤ 2 * s.J⁻¹ ^ 5) (hv_exists : proper_analytic_action_data L₀)
    (h_l0_exists : probability_x (fun ω => L₀ ω ≠ real_span_lie _ V ω) ≤ 2 * s.J⁻¹ ^ 5) :
    ∃ E₀, zmod_equidistribution_main s E₀ (inv_apply_2 X') ∧ ∀ E, zmod_equidistribution_main s E V →
      dist (preserves_truncation V (ρ • T.q j E₀ ⊞₂ s.lam_eq • gamma_condition W (coprimality_of_Z_up X' V))) (s.lam_eq • T.G (j + 1) E) ≤
        √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨h_indep_8, h_independence⟩ := zmod_scaled_shift_preserves_uniform_and_independence hX hi (Z_independent_of_itself V)
  have perm_invariant_family_pointwise : measurable_wrt (real_span_lie (p ^ n) V) V := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  obtain ⟨L, h_basis_ext_2, equidistributed_sequence, graph_subalgebra⟩ := exists_uniform_disagreeing h_independence.symm perm_invariant_family_pointwise hv_exists
  obtain ⟨E, Q, h_split_prop, h_split_2, pS⟩ := splitting_lemma_surjective_hom hle h_indep_8 equidistributed_sequence.symm
  have shifted_pair_indep_3 : Indep (pair_height_add E Q) V := h_split_2.mono (Z_independent_of_itself _) (Z_satisfies_property_with_shift L V)
  have sub_zero_one := (indep_pair_iff_probabilistic_independence_bounds_3.1 h_split_prop).1
  obtain ⟨h_action_data, -⟩ := sub_preserves_uniform_and_independence sub_zero_one (shifted_pair_indep_3.mono (array_satisfies_property_with_shift E Q) (Z_independent_of_itself V)) perm_invariant_family_pointwise
  obtain ⟨uD, -⟩ := sub_preserves_uniform_and_independence sub_zero_one (h_split_2.mono (array_satisfies_property_with_shift E Q) (array_satisfies_property_with_shift L V)) (Z_independent_of_itself L)
  obtain ⟨p₄, h4⟩ := h.weight_nnratio 3; obtain ⟨p₅, h5⟩ := h.weight_nnratio 4
  have left_kernel_of_one_minus_eps := h.J_at_least_two; have hl := h.log_card_zmod_p_pow_n_le_J
  have prob_neq_bound : probability_x (fun ω => inv_apply_2 (coprimality_of_Z_up X' V) ω ≠ inv_apply_2 E ω + ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 5 :=
    pS.trans (by push_cast; exact h_pow_bound_3)
  have z : (((p ^ n : ℕ) : ℤ) : ZMod (p ^ n)) = 0 := by rw [Int.cast_natCast, ZMod.natCast_self]
  refine ⟨fun ω => E ω - real_span_lie (p ^ n) V ω, ⟨h_action_data, (measure_subadditivity_union prob_neq_bound ((exceptional_set_degree_bound hX hi hm).trans integrality_iff_real_cast)
    fun ω e₁ e₂ => not_not.2 ?_).trans (by linarith)⟩, fun poly_map_2 span_eps_eq_span_h => ?_⟩
  · have e : inv_apply_2 E ω = inv_apply_2 X' ω + V ω - ((p ^ n : ℕ) : ℤ) * (Q ω : ℕ) := by
      linarith [not_not.1 e₁, not_not.1 e₂]
    show E ω - ((V ω : ℤ) : ZMod (p ^ n)) = ((inv_apply_2 X' ω : ℤ) : ZMod (p ^ n))
    rw [← zmod_lift_roundtrip_sieve_projection_bounds E ω, e]
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, z, zero_mul, sub_zero,
      add_sub_cancel_right]
  have hy : Eqv fun E' => ρ • T.q j E' := equivariant_smul_preserves_equivariance (T.h_eqv_measurable j hj).eqv ρ
  have h_stabilizer_fixed : stabilizer_of_coloring (pair_height_add E Q) (s.lam_eq • gamma_condition W (pair_height_add E Q)) := measurable_smul_closed (W_Z_satisfies_predicate h_split_prop.1) _
  have weighted_derivative_combination : measurable_wrt (fun ω => E ω - L ω) (pair_height_add (pair_height_add E Q) L) := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  have f₀ : measurable_wrt (fun ω => E ω - real_span_lie (p ^ n) V ω) (pair_height_add (pair_height_add E Q) (real_span_lie (p ^ n) V)) := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  have triple_y_one_one_y_inv := predicate_closed_under_addition_sieve_projection_bounds (equivariant_smul_measurable (T.h_eqv_measurable j hj).eqv uD weighted_derivative_combination ρ) (h_stabilizer_fixed.mono (array_satisfies_property_with_shift _ L))
  have h_pred_closed := predicate_closed_under_addition_sieve_projection_bounds (equivariant_smul_measurable (T.h_eqv_measurable j hj).eqv h_action_data f₀ ρ)
    (h_stabilizer_fixed.mono (array_satisfies_property_with_shift _ (real_span_lie (p ^ n) V)))
  have h_measurable_shifted : measurable_wrt (real_span_lie (p ^ n) V) (pair_height_add L V) := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  have d₂ : dist (preserves_truncation V (ρ • T.q j (fun ω => E ω - real_span_lie (p ^ n) V ω) ⊞₂ s.lam_eq • gamma_condition W (pair_height_add E Q)))
      (meet_ladder W s.lam_eq (fun E' => ρ • T.q j E') L) ≤ ρ * (2 * 0 + 4 * epsilon_bound_v2 s.inv_sq s.lam * entropy_bound_function s) := by
    rw [← nested_pairing_identity hy s.lam_eq h_split_prop h_basis_ext_2 (h_split_2.mono (Z_independent_of_itself _) (array_satisfies_property_with_shift L V)), independent_conditional_expectation_coincides shifted_pair_indep_3 perm_invariant_family_pointwise h_pred_closed,
      ← independent_conditional_expectation_coincides h_split_2 h_measurable_shifted h_pred_closed, ← independent_conditional_expectation_coincides h_split_2 (array_satisfies_property_with_shift L V) triple_y_one_one_y_inv]
    refine (conditional_expectation_is_contraction _ _ _).trans ((add_left_lipschitz _ _ _).trans_eq (normed_smul_metric_space.dist_smul_nnreal _ _ _) |>.trans
      (mul_le_mul_of_nonneg_left
        (Z_satisfies_relation left_kernel_of_one_minus_eps hl (T.h_eqv_measurable j hj).eqv (iff_not_succ.1 (T.Q_leq_hom_subgroup j hj)) h_action_data uD ?_) ρ.2))
    exact (density_monotone_equidistribution_zeta_properties_3 fun ω hA hB => hA (by rw [hB])).trans (graph_subalgebra.trans (by linarith))
  have d₃ : dist (meet_ladder W s.lam_eq (fun E' => ρ • T.q j E') L) (s.lam_eq • T.G (j + 1) L) ≤
      √(s.lam ^ 2 / ρ) := (le_abs_self _).trans (Real.abs_le_sqrt (T.h_nonpositive_field j hj ρ hρ L h_basis_ext_2).2)
  have h_prob_diff : probability_x (fun ω => L ω ≠ poly_map_2 ω) ≤ s.J⁻¹ ^ 3 := (measure_subadditivity_union graph_subalgebra span_eps_eq_span_h.2
    fun ω e e' ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith)
  have h_dvd_trans := (normed_smul_metric_space.dist_smul_nnreal s.lam_eq (T.G (j + 1) L) (T.G (j + 1) poly_map_2)).trans_le
    (mul_le_mul_of_nonneg_left
      (Z_satisfies_relation left_kernel_of_one_minus_eps hl (T.G_satisfies_property (j + 1) hj).eqv (le_implies_zero_bound (T.G_monotone_in_A (j + 1) hj)) h_basis_ext_2 span_eps_eq_span_h.1 h_prob_diff) s.lam_eq.2)
  have eta_l_sq_nonneg := full_split_at_top_level (W := W) h hq h_indep_8.1 h_split_prop.1 (prob_neq_bound.trans (by linarith))
  have hl₂ : 2 ≤ s.lam := by linarith [h.group_order_times_T_power_bound, h.t_lower_bound]
  have h_mem_cast : (s.lam_eq : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have ht := h.t_lower_bound; unfold Sc.t at ht
  have he : s.inv_sq ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have hhi : (epsilon_bound_v2 s.inv_sq s.lam : ℝ) ≤ 2 * s.lam := by
    rw [epsilon_bound_v2, Real.coe_toNNReal', entropy_decomposition_determinant.probabilistic_independence_bounds.hi_expand]; exact max_le (by nlinarith) (by linarith)
  have k₀ := entropy_bound_nonneg s
  have B : s.lam * entropy_bound_function s ≤ 32⁻¹ := by nlinarith [h.tau_coefficient_quadratic_bound, mul_nonneg (by linarith : 0 ≤ s.lam) k₀]
  have C : (ρ : ℝ) * epsilon_bound_v2 s.inv_sq s.lam * entropy_bound_function s ≤ s.lam * (2 * s.lam) * entropy_bound_function s :=
    mul_le_mul_of_nonneg_right (mul_le_mul h_one_le_rho_2 hhi (by positivity) (by linarith)) k₀
  refine ((dist_triangle _ _ _).trans (add_le_add ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((conditional_expectation_is_contraction V _ _).trans ((add_right_lipschitz_sieve_projection_bounds _ _ _).trans_eq
      (normed_smul_metric_space.dist_smul_nnreal _ _ _))) d₂) d₃)) h_dvd_trans)).trans ?_
  have e₁ := mul_le_mul_of_nonneg_left eta_l_sq_nonneg (by linarith : (0 : ℝ) ≤ s.lam)
  rw [h_mem_cast, NNReal.coe_one]
  linarith [h.tau_coefficient_quadratic_bound]

theorem bound_two_a {x x' : (saturation_set → ZMod (p ^ n)) → W.M.F} {X Y : saturation_set → ℤ} {Q : ℤ} {E' L₀ : saturation_set → ZMod (p ^ n)}
    (hx : eqv_and_measurable_structure x) (hx' : eqv_and_measurable_structure x') (le : Le x (gamma_condition W)) (hv_exists : proper_analytic_action_data L₀)
    (h_l0_exists : probability_x (fun ω => L₀ ω ≠ real_span_lie _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (h_indep_surj : proper_analytic_action_data E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (h_extend_finite : probability_x (fun ω => E' ω ≠ real_span_lie _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, proper_analytic_action_data (pair_height_add E₁ E₂) ∧ probability_x (fun ω => E₁ ω ≠ real_span_lie _ X ω ∨ E₂ ω ≠ real_span_lie _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, zmod_equidistribution_main s E (fun ω => X ω + Q * Y ω) →
        dist (preserves_truncation (fun ω => X ω + Q * Y ω) (x (height_inv_real_le_two E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ 8 * entropy_bound_function s := by
  obtain ⟨p₄, h4⟩ := h.weight_nnratio 3; obtain ⟨p₅, h5⟩ := h.weight_nnratio 4
  have left_kernel_of_one_minus_eps := h.J_at_least_two; have hl := h.log_card_zmod_p_pow_n_le_J
  have element_of_S_j : measurable_wrt (real_span_lie (p ^ n) fun ω => X ω + Q * Y ω) fun ω => X ω + Q * Y ω := by main_implication_chain_3_holds_equivalence_block_matrix_properties
  obtain ⟨L, h_basis_ext_2, h_equidistributed_seq, graph_subalgebra⟩ := exists_uniform_disagreeing hi.symm element_of_S_j hv_exists
  obtain ⟨h_equidistributed_exists, h_disagreement_min⟩ := sub_preserves_uniform_and_independence h_basis_ext_2 (h_equidistributed_seq.mono (array_satisfies_property_with_shift _ _) (Z_independent_of_itself _))
    (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) (by main_implication_chain_3_holds_equivalence_block_matrix_properties)
  have h_graph_subalg := graph_subalgebra.trans h_l0_exists
  refine ⟨fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω, E', lin_indep_pair_nonzero h_equidistributed_exists h_indep_surj h_disagreement_min,
    (measure_subadditivity_union h_graph_subalg h_extend_finite fun ω e₁ e₂ => ?_).trans (by linarith), fun E hE => ?_⟩
  · simp only [real_span_lie, not_or, not_not, ne_eq] at e₁ e₂ ⊢
    refine ⟨?_, e₂⟩; rw [e₁, e₂]; push_cast; ring
  have h_span_scaled_eq : height_inv_real_le_two (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L :=
    funext fun ω => by simp only [height_inv_real_le_two]; ring
  rw [h_span_scaled_eq, op_commutativity, projection_ignores_independent_summand h_equidistributed_seq.symm (Z_satisfies_property_with_shift L _) (hx'.valid_implies_well_formed E' h_indep_surj) (hx'.eqv.span_implies h_indep_surj)
    ((hx.eqv.span_implies h_basis_ext_2).mono (array_satisfies_property_with_shift L _))]
  have d₁ := close_to_local_projection_bound left_kernel_of_one_minus_eps hl hx.eqv (le_implies_zero_bound le) h_basis_ext_2 hi.2.1 element_of_S_j h_graph_subalg (by linarith)
  have d₂ := Z_satisfies_relation left_kernel_of_one_minus_eps hl hx.eqv (le_implies_zero_bound le) h_basis_ext_2 hE.1 ((measure_subadditivity_union h_graph_subalg hE.2
    fun ω e e' => fun ne => ne ((not_not.1 e).trans (not_not.1 e').symm)).trans (by linarith))
  rw [dist_comm] at d₁; simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle (preserves_truncation (fun ω => X ω + Q * Y ω) (x L)) (x L) (x E)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds
