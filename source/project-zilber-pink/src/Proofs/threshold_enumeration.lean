import Proofs.sieve_bilinear_implication_chain
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.sieve_parameter_context (indicator_nonneg_real primrec_fst_of_tuple)
open bounded_height_framework.E (integer_valued_function bounded_prime_predicate transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block seminorm_structure)

namespace dependency_structure

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

theorem tau_length_upper_bound {l : ι} (hτ : τ l ≤ 1) : threshold_count K τ l ≤ K.Q ^ 13 + 1 := by
  have h1 : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h1)

theorem tau_length_two_sided_bound {l : ι} (hτ : τ l ≤ 1) :
    1 ≤ threshold_count K τ l ∧ threshold_count K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ threshold_count K τ l ∧
      threshold_count K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, tau_length_upper_bound hτ, ?_, ?_⟩
  · show (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 1 ≤ ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ)
    push_cast
    linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · show ((⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1 : ℕ) : ℝ) ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 + 2
    push_cast
    linarith [Nat.ceil_lt_add_one hx]

theorem tau_length_is_succ (l : ι) : ∃ c, threshold_count K τ l = c + 1 := ⟨_, rfl⟩

theorem enumeration_succ_case (β : partition_block dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    enumerate_inl_index K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem enumeration_injective_threshold_count_coefficient_bounds {β β' : partition_block dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    enumerate_inl_index K dep β i = enumerate_inl_index K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [enumerate_inl_index, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [enumerate_inl_index] at h
  | _ + 1, 0, _, _, h => by simp [enumerate_inl_index] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [enumeration_succ_case β (Nat.le_of_succ_le_succ hi), enumeration_succ_case β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem enumeration_never_inr (β β' : partition_block dep) : ∀ i, enumerate_inl_index K dep β i ≠ .inr (β', true)
  | 0 => by simp [enumerate_inl_index]
  | _ + 1 => by simp [enumerate_inl_index]

theorem enumeration_weight_formula (β : partition_block dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep β i) = K.bound_value + i * K.L
  | 0, _ => by simp [enumerate_inl_index, weight_function_sieve_bilinear_intersection_axioms]
  | i + 1, hi => by
    rw [enumeration_succ_case β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem enumeration_matches (hτ : ∀ l, τ l ≤ 1) (β : partition_block dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) → coefficient_with_base K dep τ (enumerate_inl_index K dep β i, j) = indicator_nonneg_real (G.partition_block.snd_2 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [enumeration_succ_case β (Nat.le_of_succ_le_succ (hi.trans (tau_length_upper_bound (hτ _))))]
    exact if_pos hi

theorem composition_identity_threshold_count_coefficient_bounds (hτ : ∀ l, τ l ≤ 1) (β : partition_block dep) (j : Fin n) :
    coefficient_zero_on_inr K dep τ (lift_to_extended_index K dep τ (β, false), j) = indicator_nonneg_real (G.partition_block.snd_2 β) (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)) j := by
  obtain ⟨c, hc⟩ := tau_length_is_succ (K := K) (τ := τ) (G.partition_block.b_matrix_equality_from_gamma β)
  have mat_vec_eq_delta : c ≤ K.Q ^ 13 := by
    have := tau_length_upper_bound (K := K) (hτ (G.partition_block.b_matrix_equality_from_gamma β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show coefficient_zero_on_inr K dep τ (enumerate_inl_index K dep β (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)), j) = _
  rw [hc, enumeration_succ_case β mat_vec_eq_delta]
  exact if_pos hc.ge

theorem cast_to_fin {o : ℕ} (ho : o < n) (i : ℕ) : (indicator_nonneg_real (n := n) o i : Fin n → ℝ≥0) = indicator_offset ⟨o, ho⟩ i := by
  funext j
  unfold indicator_nonneg_real indicator_offset
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem consecutive_relation (hS : CoefficientData K dep τ) (β : partition_block dep) (i : ℕ) :
    interleave_condition (indicator_nonneg_real (n := n) (G.partition_block.snd_2 β) (i + 1)) (indicator_nonneg_real (G.partition_block.snd_2 β) i) := by
  have ho : G.partition_block.snd_2 β < n := lt_of_lt_of_le β.2 (hS.dep_pos_and_le_n (G.partition_block.b_matrix_equality_from_gamma β)).2
  rw [cast_to_fin ho, cast_to_fin ho]
  exact indicator_offset_interleave_condition _ i

theorem injective_threshold_count_coefficient_bounds (hτ : ∀ l, τ l ≤ 1) : Function.Injective (lift_to_extended_index K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change enumerate_inl_index K dep β (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)) = enumerate_inl_index K dep β' (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β')) at h
    rw [(enumeration_injective_threshold_count_coefficient_bounds (tau_length_upper_bound (hτ _)) (tau_length_upper_bound (hτ _)) h).1]
  · exact absurd h (enumeration_never_inr (K := K) β β' (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)))
  · exact absurd h.symm (enumeration_never_inr (K := K) β' β (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β')))
  · change (Sum.inr (β, true) : separating_model_data K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem support_characterization_threshold_count_coefficient_bounds (ω : ι → ℝ≥0) :
    (∀ α j, coefficient_extended_true K dep τ ω (lift_to_extended_index K dep τ α, j) = coefficient_true_branch K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (lift_to_extended_index K dep τ) → coefficient_extended_true K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := tau_length_is_succ (K := K) (τ := τ) (G.partition_block.b_matrix_equality_from_gamma β)
      show coefficient_extended_true K dep τ ω (enumerate_inl_index K dep β (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)), j) = coefficient_true_branch K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := lift_to_extended_index K dep τ) (β, true))).elim

theorem card_sets_bounded_by_two_Q_pow_fourteen (hN : K.parameter_constraints_scaled_element_existence) (hS : CoefficientData K dep τ) :
    Fintype.card (separating_model_data K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (seminorm_structure dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.hundred_q_pow_i_le_q_pow_j_nat (i := 0) (j := 13) (by norm_num)
  have key : Fintype.card (partition_block dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (partition_block dep) * (K.Q ^ 13 + 3) ≤ K.Q * (K.Q ^ 13 + 3) := Nat.mul_le_mul_right _ hc
      _ ≤ K.Q * (2 * K.Q ^ 13) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * K.Q ^ 14 := by ring
  have h1 : Fintype.card (partition_block dep) * (K.Q ^ 13 + 1) ≤ Fintype.card (partition_block dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have h2 : Fintype.card (partition_block dep) * 2 ≤ Fintype.card (partition_block dep) * (K.Q ^ 13 + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have e : Fintype.card (partition_block dep) * (K.Q ^ 13 + 1) + Fintype.card (partition_block dep) * 2 =
      Fintype.card (partition_block dep) * (K.Q ^ 13 + 3) := by ring
  simp only [separating_model_data, index_pair_type_sieve_bilinear_intersection_axioms, seminorm_structure, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem coefficient_pointwise_bound (o i : ℕ) (j : Fin n) : (indicator_nonneg_real o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold indicator_nonneg_real
  split_ifs <;> simp

theorem coefficient_sum_bound_by_i_plus_n (o i : ℕ) : ∑ j : Fin n, (indicator_nonneg_real o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (indicator_nonneg_real o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => coefficient_pointwise_bound o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem coefficient_sum_bound_three_Q_pow_thirteen (hN : K.parameter_constraints_scaled_element_existence) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (indicator_nonneg_real o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := coefficient_sum_bound_by_i_plus_n (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.n_le_q
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by simpa using hN.q_pow_monotone (i := 1) (j := 13) (by norm_num)
  have h5 := hN.q_pow_ge_one 13
  linarith

theorem double_sum_bound_by_card_times_M {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_bound_for_elements_threshold_count_coefficient_bounds_2 (hN : K.parameter_constraints_scaled_element_existence) (y : index_pair_type_sieve_bilinear_intersection_axioms K dep) : ∑ j, (coefficient_inl K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma y.1)
  · simp only [coefficient_inl, if_pos hc]
    exact coefficient_sum_bound_three_Q_pow_thirteen hN (Nat.succ_le_of_lt y.2.2)
  · simp only [coefficient_inl, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_bound_for_elements_threshold_count_coefficient_bounds_3 (hN : K.parameter_constraints_scaled_element_existence) : ∀ x : separating_model_data K dep, ∑ j, (coefficient_with_base K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_bound_for_elements_threshold_count_coefficient_bounds_2 hN y
  | .inr (β, false) => coefficient_sum_bound_three_Q_pow_thirteen hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_bound_for_elements_threshold_count_coefficient_bounds_4 (hN : K.parameter_constraints_scaled_element_existence) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : seminorm_structure dep, ∑ j, (coefficient_true_branch K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.partition_block.b_matrix_equality_from_gamma β) = τ (G.partition_block.b_matrix_equality_from_gamma β)
    · simp only [coefficient_true_branch, if_pos hc]
      exact coefficient_sum_bound_three_Q_pow_thirteen hN (tau_length_upper_bound (hτ _))
    · simp only [coefficient_true_branch, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem product_bound_c_times_three_Q_pow_thirteen (hN : K.parameter_constraints_scaled_element_existence) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.q_at_least_100]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem construct_instance_from_conditions (hN : K.parameter_constraints_scaled_element_existence) (hS : CoefficientData K dep τ) : dependency_structure K dep τ where
  ideal_span_implies_ker_membership _ := tau_length_two_sided_bound (hS.tau _)
  successor_map_injective _ _ _ _ hi hi' h := enumeration_injective_threshold_count_coefficient_bounds hi hi' h
  h_no_split_inr β β' i := enumeration_never_inr β β' i
  h_index_split_inl x := enumeration_succ_case x.1 (Nat.le_of_lt_succ x.2.2)
  weight_formula β i hi := enumeration_weight_formula β i hi
  coeff_weight_eq β i j hi := enumeration_matches hS.tau β i j hi
  opaque_zero_le β j := composition_identity_threshold_count_coefficient_bounds hS.tau β j
  interlacing_bounds β i := consecutive_relation hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change has_int_sieve_bilinear_intersection_axioms_2.int (enumerate_inl_index K dep β (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β))) = false
      cases threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) <;> rfl
    | (_, true) => rfl⟩
  fin3_embedding_injective := injective_threshold_count_coefficient_bounds hS.tau
  coeff_extended_eq_true ω := support_characterization_threshold_count_coefficient_bounds ω
  card := by
    obtain ⟨h1, h2, h3⟩ := card_sets_bounded_by_two_Q_pow_fourteen hN hS
    have h_pow_le_4 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.q_lower_bound])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans h_pow_le_4, h2.trans h_pow_le_4, h3.trans h_pow_le_4⟩
  size x := by
    have hzs := hN.span_inclusion
    have left_kernel_of_one_minus_eps : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.j_positive.le (hN.q_pow_pos 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.span_inclusion.2.2.2.2.2) (Nat.cast_nonneg _)
    have hW : K.growth_rate_param ≤ K.bound_value := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      have hy : (y.2 : ℕ) + 1 ≤ K.Q ^ 13 + 1 := Nat.succ_le_of_lt y.2.2
      refine ⟨⟨_, hy, rfl⟩, ?_⟩
      show K.growth_rate_param ≤ K.bound_value + (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
      have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.L := mul_nonneg (Nat.cast_nonneg _) hN.L_pos.le
      linarith
    | .inr (_, false) =>
      exact ⟨⟨0, Nat.zero_le _, (by simp : K.bound_value = K.bound_value + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨rfl, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, mem_adjoin_inverse_eval⟩ := card_sets_bounded_by_two_Q_pow_fourteen hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (double_sum_bound_by_card_times_M _ _ (sum_bound_for_elements_threshold_count_coefficient_bounds_2 hN)).trans (product_bound_c_times_three_Q_pow_thirteen hN hY)
    · exact (double_sum_bound_by_card_times_M _ _ (sum_bound_for_elements_threshold_count_coefficient_bounds_3 hN)).trans (product_bound_c_times_three_Q_pow_thirteen hN hI)
    · exact (double_sum_bound_by_card_times_M _ _ (sum_bound_for_elements_threshold_count_coefficient_bounds_4 hN hS.tau ω)).trans (product_bound_c_times_three_Q_pow_thirteen hN mem_adjoin_inverse_eval)

end dependency_structure

theorem filtration_step_properties_holds : prop_alias_filtration_step_properties := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact dependency_structure.construct_instance_from_conditions hN hS

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
