module

public import Proofs.algebraic_independence_bounding

@[expose] public section

noncomputable section

namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class

variable {G H K : ℕ → ℕ}

private lemma good_function_lower_bound_bounded_complexity_framework (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : 2 * (b + 1) ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 := hG.2 b
  nlinarith

private lemma iterate_monotone_teichmuller_lift_construction_3 (hG : good_function_structure_probabilistic_independence_bounds G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b :=
  Function.monotone_iterate_of_id_le (fun x => by have := good_function_lower_bound_bounded_complexity_framework hG x; simp only [id]; omega) h b

private lemma iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg (hG : good_function_structure_probabilistic_independence_bounds G) {n : ℕ} (hn : 1 ≤ n) (b : ℕ) : G b ≤ G^[n] b := by
  simpa using iterate_monotone_teichmuller_lift_construction_3 hG hn b

private lemma good_function_iterate_exponential_bound (hG : good_function_structure_probabilistic_independence_bounds G) (k b : ℕ) : 2 ^ k ≤ G^[k] b + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    have := good_function_lower_bound_bounded_complexity_framework hG (G^[k] b)
    omega

private lemma power_bounded_by_iterate (hG : good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : 99 ^ i ≤ G^[99] b := by
  have h1 : 99 ^ i ≤ 99 ^ 9 := Nat.pow_le_pow_right (by norm_num) hi
  have h2 : (99 : ℕ) ^ 9 < 2 ^ 99 := by norm_num
  exact Nat.lt_succ_iff.mp ((h1.trans_lt h2).trans_le (good_function_iterate_exponential_bound hG 99 b))

private lemma good_function_iterate_is_good (hG : good_function_structure_probabilistic_independence_bounds G) {n : ℕ} (hn : 1 ≤ n) : good_function_structure_probabilistic_independence_bounds G^[n] :=
  ⟨hG.1.iterate n, fun b => (hG.2 b).trans (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hG hn b)⟩

private lemma good_function_iterate_power_le_ackermann (hG : good_function_structure_probabilistic_independence_bounds G) {i : ℕ} (hi : i ≤ 9) (b : ℕ) : G^[99 ^ i] b ≤ iterated_99_composition G b :=
  iterate_monotone_teichmuller_lift_construction_3 hG (power_bounded_by_iterate hG hi b) b

private lemma G_le_f_omega (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : G b ≤ iterated_99_composition G b := by
  simpa using good_function_iterate_power_le_ackermann hG (i := 0) (Nat.zero_le 9) b

private lemma ackermann_of_good_is_good (hG : good_function_structure_probabilistic_independence_bounds G) : good_function_structure_probabilistic_independence_bounds (iterated_99_composition G) :=
  ⟨fun a _ hab => (iterate_monotone_teichmuller_lift_construction_3 hG (hG.1.iterate 99 hab) a).trans (hG.1.iterate _ hab),
    fun b => (hG.2 b).trans (G_le_f_omega hG b)⟩

private lemma iterate_monotone_comparison (hK : Monotone K) (h : ∀ b, H b ≤ K b) (n b : ℕ) : H^[n] b ≤ K^[n] b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (h _).trans (hK ih)

private lemma ackermann_monotone_in_upper_bound (hK : good_function_structure_probabilistic_independence_bounds K) (h : ∀ b, H b ≤ K b) (b : ℕ) : iterated_99_composition H b ≤ iterated_99_composition K b :=
  (iterate_monotone_comparison hK.1 h _ b).trans (iterate_monotone_teichmuller_lift_construction_3 hK (iterate_monotone_comparison hK.1 h 99 b) b)

private lemma lift_from_iterate_dominates (hG : good_function_structure_probabilistic_independence_bounds G) (i : ℕ) : Lift G^[99 ^ i] G^[99 ^ (i + 1)] :=
  ⟨good_function_iterate_is_good hG (Nat.one_le_pow _ _ (by norm_num)), fun b => by rw [← Function.iterate_mul, pow_succ]⟩

theorem main_implication_with_many_hypotheses : main_implication_with_many_hypotheses_2 := by
  intro height_closed_under_ring_ops bounded_degree_polynomial_representation_height_integrality_etal count dependent h_intro_69 aeval_power_series_eval_eq_zero h_cramer cramer cramer_hypothesis quot span simple deriv norm
    h_apply_3 evaluation_complexity_bound_instance etale integral_basis_existence_derivation_logarithmic_matrix monic_polynomial_from_mvp_instance integral integral_operator G G' left_kernel_of_one_minus_eps
  obtain ⟨hG, hTop⟩ := left_kernel_of_one_minus_eps
  have hJ1 := ackermann_of_good_is_good hG
  have hJ2 := ackermann_of_good_is_good hJ1
  have h_lift_dominates := lift_from_iterate_dominates hG
  have h_lift_dominates_2 := lift_from_iterate_dominates hJ2
  have level_relation_iter : ∀ j ≤ 9, ∀ i, level_relation 1 G^[99 ^ j] (iterated_99_composition (iterated_99_composition G))^[99 ^ i] := fun j hj i =>
    ⟨good_function_iterate_is_good hG (Nat.one_le_pow _ _ (by norm_num)), fun b =>
      (ackermann_monotone_in_upper_bound hJ1 (good_function_iterate_power_le_ackermann hG hj) b).trans
        (iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg hJ2 (Nat.one_le_pow _ _ (by norm_num)) b)⟩
  have lift_zmod_cone_evaluation_decomposition : ∀ i ≤ 8, Lift (iterated_99_composition (iterated_99_composition G))^[99 ^ i] G' := fun i hi =>
    ⟨(h_lift_dominates_2 i).1, fun b => ((h_lift_dominates_2 i).2 b).trans
      ((good_function_iterate_power_le_ackermann hJ2 (by omega) b).trans (hTop b))⟩
  have level_relation_2 : level_relation 1 G^[99 ^ 1] G' :=
    ⟨good_function_iterate_is_good hG (by norm_num), fun b => (ackermann_monotone_in_upper_bound hJ1 (good_function_iterate_power_le_ackermann hG (by norm_num)) b).trans
      ((G_le_f_omega hJ2 b).trans (hTop b))⟩
  have height_closed_2 := height_closed_under_ring_ops _ _ (h_lift_dominates 0)
  have h_count := count _ _ (h_lift_dominates 0)
  have dependent_term := dependent _ _ (h_lift_dominates 1) height_closed_2 h_count
  have h_height_closed_4 := height_closed_under_ring_ops _ _ (h_lift_dominates 2)
  have applied_lemma := h_intro_69 _ _ (h_lift_dominates 2) dependent_term
  have term_xkxbne : ∀ i, number_field_p_adic_transfer (iterated_99_composition (iterated_99_composition G))^[99 ^ i] := fun i =>
    bounded_degree_polynomial_representation_height_integrality_etal _ _ (level_relation_iter 1 (by norm_num) i) height_closed_2
  have integral_basis_log_matrix := integral_basis_existence_derivation_logarithmic_matrix _ _ (level_relation_iter 3 (by norm_num) 5) h_height_closed_4 applied_lemma
  have height_closed := height_closed_under_ring_ops _ _ (h_lift_dominates_2 0)
  have h_height_closed_3 := height_closed_under_ring_ops _ _ (h_lift_dominates_2 1)
  have h_count_2 := count _ _ (h_lift_dominates_2 1)
  have h_eval_zero_4 := aeval_power_series_eval_eq_zero _ _ (h_lift_dominates_2 1)
  have h_cramer_4 := cramer _ _ (h_lift_dominates_2 1) height_closed (term_xkxbne 1)
  have h_closed_under_ops := height_closed_under_ring_ops _ _ (h_lift_dominates_2 2)
  have h_count_4 := count _ _ (h_lift_dominates_2 2)
  have h_series_eval_zero := aeval_power_series_eval_eq_zero _ _ (h_lift_dominates_2 2)
  have h_dependent := dependent _ _ (h_lift_dominates_2 2) h_height_closed_3 h_count_2
  have h_apply_4 := h_cramer _ _ (h_lift_dominates_2 2) h_eval_zero_4
  have h_cramer_3 := cramer _ _ (h_lift_dominates_2 2) h_height_closed_3 (term_xkxbne 2)
  have applied_result_2 := cramer_hypothesis _ _ (h_lift_dominates_2 2) h_height_closed_3 h_cramer_4
  have height_ring_ops := height_closed_under_ring_ops _ _ (h_lift_dominates_2 3)
  have h_count_3 := count _ _ (h_lift_dominates_2 3)
  have h_dependent_2 := dependent _ _ (h_lift_dominates_2 3) h_closed_under_ops h_count_4
  have h_applied_8 := h_cramer _ _ (h_lift_dominates_2 3) h_series_eval_zero
  have cramer_result := cramer _ _ (h_lift_dominates_2 3) h_closed_under_ops (term_xkxbne 3)
  have h_aux_bound_2 := cramer_hypothesis _ _ (h_lift_dominates_2 3) h_closed_under_ops h_cramer_3
  have quot_result_2 := quot _ _ (h_lift_dominates_2 3) (term_xkxbne 3) h_dependent h_apply_4 applied_result_2
  have h_height_closed_2 := height_closed_under_ring_ops _ _ (h_lift_dominates_2 4)
  have count_bound := count _ _ (h_lift_dominates_2 4)
  have simplicity_witness := simple _ _ (h_lift_dominates_2 4)
  have dep_result := dependent _ _ (h_lift_dominates_2 4) height_ring_ops h_count_3
  have rank_bound_2 := h_intro_69 _ _ (h_lift_dominates_2 4) h_dependent_2
  have h_eval_zero_2 := h_cramer _ _ (h_lift_dominates_2 4) (aeval_power_series_eval_eq_zero _ _ (h_lift_dominates_2 3))
  have h_cramer_2 := cramer _ _ (h_lift_dominates_2 4) height_ring_ops (term_xkxbne 4)
  have applied_lemma_2 := cramer_hypothesis _ _ (h_lift_dominates_2 4) height_ring_ops cramer_result
  have quot_result := quot _ _ (h_lift_dominates_2 4) (term_xkxbne 4) h_dependent_2 h_applied_8 h_aux_bound_2
  have h_wronskian_val := h_apply_3 _ _ (h_lift_dominates_2 4) h_count_3
  have h_span_3 := span _ _ (h_lift_dominates_2 4) height_ring_ops (term_xkxbne 4) h_dependent_2 cramer_result h_aux_bound_2 quot_result_2
  have top := lift_zmod_cone_evaluation_decomposition 5 (by norm_num)
  exact ⟨height_closed_under_ring_ops _ _ top, bounded_degree_polynomial_representation_height_integrality_etal _ _ level_relation_2 height_closed_2, dependent _ _ top h_height_closed_2 count_bound,
    h_intro_69 _ _ top dep_result, quot _ _ top (term_xkxbne 5) dep_result h_eval_zero_2 applied_lemma_2,
    span _ _ top h_height_closed_2 (term_xkxbne 5) dep_result h_cramer_2 applied_lemma_2 quot_result, simple _ _ top,
    deriv _ _ top h_height_closed_2 (term_xkxbne 5) simplicity_witness, norm _ _ top (term_xkxbne 5),
    etale _ _ top evaluation_complexity_bound_instance h_wronskian_val,
    integral _ _ top monic_polynomial_from_mvp_instance (term_xkxbne 5) rank_bound_2 h_span_3 integral_basis_log_matrix,
    integral_operator _ _ top (term_xkxbne 5) rank_bound_2⟩

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
