import Proofs.sieve_bilinear_implication
import Proofs.q_power_monotonicity

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open bounded_height_framework.E.ultrafilter_data (indicator_at_offset canonical_choice)
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace decomposition_structure_properties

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
    index_split_def K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  show Sum.inl (β, Fin.ofNat _ i) = _
  congr
  exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)])

theorem encoding_injective_threshold_count_coefficient_bounds {β β' : partition_block dep} : ∀ {i i' : ℕ}, i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 →
    index_split_def K dep β i = index_split_def K dep β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [index_split_def, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | 0, _ + 1, _, _, h => by simp [index_split_def] at h
  | _ + 1, 0, _, _, h => by simp [index_split_def] at h
  | i + 1, i' + 1, hi, hi', h => by
    rw [enumeration_succ_case β (Nat.le_of_succ_le_succ hi),
        enumeration_succ_case β' (Nat.le_of_succ_le_succ hi')] at h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    exact ⟨h.1, by rw [h.2]⟩

theorem enumeration_never_inr (β β' : partition_block dep) : ∀ i, index_split_def K dep β i ≠ .inr (β', true)
  | 0 => by simp [index_split_def]
  | _ + 1 => by simp [index_split_def]

theorem valuation_of_encoding_threshold_count_coefficient_bounds (β : partition_block dep) : ∀ i, i ≤ K.Q ^ 13 + 1 → S_bound K dep (index_split_def K dep β i) =
    K.bound_value + i * K.L
  | 0, _ => by simp [index_split_def, S_bound]
  | i + 1, hi => by
    rw [enumeration_succ_case β (Nat.le_of_succ_le_succ hi)]
    rfl

theorem transformed_encoding_eq (hτ : ∀ l, τ l ≤ 1) (β : partition_block dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ threshold_count K τ (G.partition_block.fst_2 β) → coefficient_with_base K dep τ (index_split_def K dep β i, j) =
        indicator_at_offset (G.partition_block.snd_2 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [enumeration_succ_case β (Nat.le_of_succ_le_succ (hi.trans (tau_length_upper_bound (hτ _))))]
    exact if_pos hi

theorem composition_identity_threshold_count_coefficient_bounds (hτ : ∀ l, τ l ≤ 1) (β : partition_block dep) (j : Fin n) :
    index_two K dep τ (pair_def K dep τ (β, false), j) = indicator_at_offset (G.partition_block.snd_2 β) (threshold_count K τ (G.partition_block.fst_2 β)) j := by
  obtain ⟨c, hc⟩ := tau_length_is_succ (K := K) (τ := τ) (G.partition_block.fst_2 β)
  have mat_vec_eq_delta : c ≤ K.Q ^ 13 := by
    have := tau_length_upper_bound (K := K) (hτ (G.partition_block.fst_2 β))
    rw [hc] at this
    exact Nat.le_of_succ_le_succ this
  show index_two K dep τ (index_split_def K dep β (threshold_count K τ (G.partition_block.fst_2 β)), j) = _
  rw [hc, enumeration_succ_case β mat_vec_eq_delta]
  exact if_pos hc.ge

theorem coeff_vector_eq {o : ℕ} (ho : o < n) (i : ℕ) : (indicator_at_offset (n := n) o i : Fin n → ℝ≥0) =
    staircase_indicator ⟨o, ho⟩ i := by
  funext j
  unfold indicator_at_offset staircase_indicator
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem consecutive_relation (hS : monomial_kind K dep τ) (β : partition_block dep) (i : ℕ) :
    interleave_condition (indicator_at_offset (n := n) (G.partition_block.snd_2 β) (i + 1)) (indicator_at_offset (G.partition_block.snd_2 β) i) := by
  have ho : G.partition_block.snd_2 β < n := lt_of_lt_of_le β.2 (hS.dep_pos_and_le_n (G.partition_block.fst_2 β)).2
  rw [coeff_vector_eq ho, coeff_vector_eq ho]
  exact staircase_interleave_condition _ i

theorem injective_threshold_count_coefficient_bounds (hτ : ∀ l, τ l ≤ 1) : Function.Injective (pair_def K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · change index_split_def K dep β (threshold_count K τ (G.partition_block.fst_2 β)) = index_split_def K dep β' (threshold_count K τ (G.partition_block.fst_2 β')) at h
    rw [(encoding_injective_threshold_count_coefficient_bounds (tau_length_upper_bound (hτ _)) (tau_length_upper_bound (hτ _)) h).1]
  · exact absurd h (enumeration_never_inr (K := K) β β' (threshold_count K τ (G.partition_block.fst_2 β)))
  · exact absurd h.symm (enumeration_never_inr (K := K) β' β (threshold_count K τ (G.partition_block.fst_2 β')))
  · change (Sum.inr (β, true) : connected_decomposition_group_action K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem support_characterization_threshold_count_coefficient_bounds (ω : ι → ℝ≥0) :
    (∀ α j, coefficient_extended_true K dep τ ω (pair_def K dep τ α, j) = sc_nnreal K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (pair_def K dep τ) → coefficient_extended_true K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · obtain ⟨c, hc⟩ := tau_length_is_succ (K := K) (τ := τ) (G.partition_block.fst_2 β)
      show coefficient_extended_true K dep τ ω (index_split_def K dep β (threshold_count K τ (G.partition_block.fst_2 β)), j) = sc_nnreal K dep τ ω ((β, false), j)
      rw [hc]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := pair_def K dep τ) (β, true))).elim

theorem card_sets_bounded_by_two_Q_pow_fourteen (hN : K.parameter_bounds_structure) (hS : monomial_kind K dep τ) :
    Fintype.card (connected_decomposition_group_action K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (is_norm_on_R2 dep) ≤ 2 * K.Q ^ 14 := by
  have hc := hS.card
  have hP : 100 ≤ K.Q ^ 13 := by simpa using hN.hundred_times_pow_Q_le_pow_Q_nat (i := 0) (j := 13) (by norm_num)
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
  simp only [connected_decomposition_group_action, index_pair_type_sieve_bilinear_intersection_axioms, is_norm_on_R2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact ⟨e ▸ key, h1.trans key, h2.trans key⟩

theorem coeff_entry_bound (o i : ℕ) (j : Fin n) : (indicator_at_offset o i j : ℝ) ≤
    (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold indicator_at_offset
  split_ifs <;> simp

theorem coefficient_sum_bound_by_i_plus_n (o i : ℕ) : ∑ j : Fin n, (indicator_at_offset o i j : ℝ) ≤ i + n := by
  have hr : ∑ j : Fin n, (if (j : ℕ) = o then (i : ℝ) else 0) =
      ∑ k ∈ Finset.range n, (if k = o then (i : ℝ) else 0) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ) else 0) n
  calc ∑ j : Fin n, (indicator_at_offset o i j : ℝ) ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => coeff_entry_bound o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, hr, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

theorem sum_coeff_entries_bound (hN : K.parameter_bounds_structure) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (indicator_at_offset o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := coefficient_sum_bound_by_i_plus_n (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 := hN.n_le_q
  have h4 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using hN.pow_Q_monotone (i := 1) (j := 13) (by norm_num)
  have h5 := hN.q_pow_ge_one 13
  linarith

theorem double_sum_bound_by_card_times_M {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  calc ∑ y, ∑ j, (f (y, j) : ℝ) ≤ ∑ _y : σ, M := Finset.sum_le_sum fun y _ => h y
    _ = Fintype.card σ * M := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_transformed_entries_bound (hN : K.parameter_bounds_structure) (y : index_pair_type_sieve_bilinear_intersection_axioms K dep) : ∑ j, (coefficient_inl K dep τ (y, j) : ℝ) ≤
    3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.fst_2 y.1)
  · simp only [coefficient_inl, if_pos hc]
    exact sum_coeff_entries_bound hN (Nat.succ_le_of_lt y.2.2)
  · simp only [coefficient_inl, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_bound_for_elements_threshold_count_coefficient_bounds_3 (hN : K.parameter_bounds_structure) : ∀ x : connected_decomposition_group_action K dep, ∑ j, (coefficient_with_base K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_transformed_entries_bound hN y
  | .inr (β, false) => sum_coeff_entries_bound hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_bound_for_elements_threshold_count_coefficient_bounds_4 (hN : K.parameter_bounds_structure) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : is_norm_on_R2 dep, ∑ j, (sc_nnreal K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)
    · simp only [sc_nnreal, if_pos hc]
      exact sum_coeff_entries_bound hN (tau_length_upper_bound (hτ _))
    · simp only [sc_nnreal, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem epsilon_sum_bound (hN : K.parameter_bounds_structure) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤
    (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.q_at_least_100]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem construct_main_object (hN : K.parameter_bounds_structure) (hS : monomial_kind K dep τ) : decomposition_structure_properties K dep τ where
  ideal_span_implies_ker_membership _ := tau_length_two_sided_bound (hS.tau _)
  successor_map_injective _ _ _ _ hi hi' h := encoding_injective_threshold_count_coefficient_bounds hi hi' h
  h_no_split_inr β β' i := enumeration_never_inr β β' i
  h_index_split_inl x := enumeration_succ_case x.1 (Nat.le_of_lt_succ x.2.2)
  weight_formula β i hi := valuation_of_encoding_threshold_count_coefficient_bounds β i hi
  coeff_weight_eq β i j hi := transformed_encoding_eq hS.tau β i j hi
  opaque_zero_le β j := composition_identity_threshold_count_coefficient_bounds hS.tau β j
  complement_indicator_relation β i := consecutive_relation hS β i
  kind := ⟨fun _ i => by cases i <;> rfl, fun
    | (β, false) => by
      change has_int_sieve_bilinear_intersection_axioms_3.int (index_split_def K dep β (threshold_count K τ (G.partition_block.fst_2 β))) = false
      cases threshold_count K τ (G.partition_block.fst_2 β) <;> rfl
    | (_, true) => rfl⟩
  fin3_embedding_injective := injective_threshold_count_coefficient_bounds hS.tau
  coeff_extended_eq_true ω := support_characterization_threshold_count_coefficient_bounds ω
  card := by
    obtain ⟨h1, h2, h3⟩ := card_sets_bounded_by_two_Q_pow_fourteen hN hS
    have h_pow_le_3 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.q_lower_bound])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans h_pow_le_3, h2.trans h_pow_le_3, h3.trans h_pow_le_3⟩
  size x := by
    have hzs := hN.root_in_subfield
    have left_kernel_of_one_minus_eps : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.j_positive.le (hN.q_pow_pos 12).le
    have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hN.root_in_subfield.2.2.2.2.2)
        (Nat.cast_nonneg _)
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
    · exact (double_sum_bound_by_card_times_M _ _ (sum_transformed_entries_bound hN)).trans (epsilon_sum_bound hN hY)
    · exact (double_sum_bound_by_card_times_M _ _ (sum_bound_for_elements_threshold_count_coefficient_bounds_3 hN)).trans (epsilon_sum_bound hN hI)
    · exact (double_sum_bound_by_card_times_M _ _ (sum_bound_for_elements_threshold_count_coefficient_bounds_4 hN hS.tau ω)).trans (epsilon_sum_bound hN mem_adjoin_inverse_eval)

end decomposition_structure_properties

theorem filtration_step_properties_alias_holds : prop_alias_filtration_step_properties := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact decomposition_structure_properties.construct_main_object hN hS

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function)
open bounded_height_framework.G (partition_block is_norm_on_R2)

private theorem step_zero_le_scaled {L : Type*} [valued_complete_lattice L] (c : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) {S : L}
    (h : S ≤ x.step 0) :
    S ≤ (c • x).step 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2, step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
    simp
  · rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hc, zero_div]
    exact h

private theorem step_zero_sup_bound_main_implication_chain_2 {L : Type*} [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L) {S : L} (hx : S ≤ x.step 0)
    (hy : S ≤ y.step 0) : S ≤ (x ⊞₂ y).step 0 := by
  have h := step_function_structure_entropy_decomposition_determinant.step_inf_le_step_sum_orthogonal_pair_lattice_steps x y 0 0
  rw [add_zero] at h
  exact (le_inf hx hy).trans h

private theorem indicator_sum_le_one_main_estimates_and_descent (n c : ℕ) :
    ∑ j : Fin n, (if (j : ℕ) = c then (1 : ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter fun j : Fin n => (j : ℕ) = c).card ≤ 1 :=
    Finset.card_le_one.2 fun i hi j hj =>
      Fin.ext ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  exact_mod_cast h

private theorem wt_insert_decomposition {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}
    (r : partition_block dep → ℝ≥0) (c : partition_block dep) (s : Finset (partition_block dep)) (hc : c ∉ s) :
    G.wt (n := n) dep 0 (fun b => if b ∈ insert c s then r b else 0) =
      r c • G.wt (n := n) dep 0 (Pi.single c 1) +
        G.wt (n := n) dep 0 (fun b => if b ∈ s then r b else 0) := by
  funext q
  obtain ⟨⟨β, full_witness_property⟩, j⟩ := q
  by_cases hβ : β = c
  · subst hβ
    simp only [G.wt, Finset.mem_insert, true_or, ite_true, hc, ite_false, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, Pi.zero_apply]
    split_ifs <;> simp
  · simp only [G.wt, Finset.mem_insert, hβ, false_or, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, ite_false, Pi.zero_apply]
    split_ifs <;> simp

private theorem main_approximation_existence_main_estimates_and_descent {A : masking_structure} {n : ℕ} {ι : Type} [Finite ι] [DecidableEq ι]
    {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜] {F : 𝒜 → integer_valued_function}
    {w : is_norm_on_R2 dep → 𝒜 → A.computable_with_exp_bound} (hR : witt_relation_structure K F w) (hfr : ∀ P, polynomial_vanishes_on_weight_matrix P w) (x : partition_block dep → A.M.F)
    (r : partition_block dep → ℕ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hx : ∀ b, K.circuit_decomposition_def F w (G.wt dep 0 (Pi.single b 1)) (x b) e 100 1) (hr : ∀ b, r b ≤ N)
    (s : Finset (partition_block dep)) (hc : s.card * (N + 2) ≤ K.Q ^ 60) :
    ∃ y : A.M.F, K.circuit_decomposition_def F w (G.wt dep 0 fun b => if b ∈ s then (r b : ℝ≥0) else 0) y
        (s.card * (N * e + 1)) 100 (s.card * (N + 2)) ∧
      ∀ S : A.M.Sub Unit, (∀ b ∈ s, S ≤ (x b).step 0) → S ≤ y.step 0 := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, fun S _ => ?_⟩
    · have hw : (G.wt (n := n) dep 0 fun b =>
          if b ∈ (∅ : Finset (partition_block dep)) then (r b : ℝ≥0) else 0) = 0 := by
        funext q
        simp [G.wt]
      rw [hw, Finset.card_empty]
      simpa using hR.zero 100 hfr
    · rw [step_function_structure_entropy_decomposition_determinant.zero_step_eq_ite]
      simp
  | @insert c s hcs ih =>
    rw [Finset.card_insert_of_notMem hcs] at hc
    obtain ⟨y, hy, hS⟩ := ih (by nlinarith)
    have h₁ : K.circuit_decomposition_def F w ((r c : ℝ≥0) • G.wt dep 0 (Pi.single c 1)) ((r c : ℝ≥0) • x c) (N * e) 100
        (N + 1) :=
      hR.mono _ _ _ _ _ _ _ _ (hR.smul _ _ _ _ _ (r c) (hx c))
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hr c) he) le_rfl (by simpa using hr c)
    have hle : N + 1 + s.card * (N + 2) ≤ K.Q ^ 60 := by nlinarith
    have h₂ := hR.box _ _ _ _ _ _ 100 _ _ h₁ hy hle
    refine ⟨(r c : ℝ≥0) • x c ⊞₂ y, ?_, fun S hS' => ?_⟩
    · rw [wt_insert_decomposition (fun b => (r b : ℝ≥0)) c s hcs, Finset.card_insert_of_notMem hcs]
      refine hR.mono _ _ _ _ _ _ _ _ h₂ (le_of_eq ?_) le_rfl (le_of_eq ?_)
      · push_cast
        ring
      · ring
    · exact step_zero_sup_bound_main_implication_chain_2 _ _ (step_zero_le_scaled _ _ (hS' c (Finset.mem_insert_self c s)))
        (hS S fun b hb => hS' b (Finset.mem_insert_of_mem hb))

private theorem floor_approximation_error_bound {ι : Type} {dep : ι → ℕ} {n : ℕ} (N : ℕ)
    (t : partition_block dep → ℝ≥0) (α : is_norm_on_R2 dep) :
    ∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
      (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)| ≤ 1 := by
  classical
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (indicator_sum_le_one_main_estimates_and_descent n (G.partition_block.snd_2 α.1))
  obtain ⟨β, full_witness_property⟩ := α
  simp only [G.wt, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  split_ifs with hj hb
  · have h₀ : 0 ≤ (N : ℝ) * t β := by positivity
    have h₁ := Nat.floor_le h₀
    have h₂ := Nat.lt_floor_add_one ((N : ℝ) * t β)
    push_cast
    rw [abs_le]
    constructor <;> linarith
  · simp
  · simp

theorem prop_implication_chain_m_holds : implication_chain_m_sieve_bilinear_intersection_axioms := by
  intro quad_form_bound filtration_from_base prop_d_main_chain prop_e_bilinear h_sieve_axioms prop_i_approx_dist A n ι _ _ K dep τ a hN hS V t ht
  have hr_applied := filtration_from_base K dep τ hN hS
  have hR : witt_relation_structure K a.F (K.prodLift_x (is_norm_on_R2 dep)) := prop_d_main_chain K hN a.F (K.prodLift_x (is_norm_on_R2 dep))
  have hw : ∀ P, polynomial_vanishes_on_weight_matrix P (K.prodLift_x (is_norm_on_R2 dep)) := ((prop_e_bilinear K).1 (is_norm_on_R2 dep)).frame
  have mem_adjoin_inverse_eval : Fintype.card (is_norm_on_R2 dep) ≤ K.Q ^ 15 := hr_applied.card.2.2
  have h_partition_card : Fintype.card (partition_block dep) ≤ K.Q ^ 15 := by
    have h := mem_adjoin_inverse_eval
    rw [Fintype.card_prod, Fintype.card_bool] at h
    omega
  set N : ℕ := K.Q ^ 20 with card_def_2
  have hN1 : 1 ≤ N := hN.q_pow_ge_one_nat 20
  have h_pos_n : (0 : ℝ) < N := by exact_mod_cast hN1
  have size_bound_2 : N + 2 ≤ K.Q ^ 21 := by
    have h₁ := hN.hundred_times_pow_Q_le_pow_Q_nat (i := 20) (j := 21) (by norm_num)
    omega
  have h_card_bound_13 : (Fintype.card (partition_block dep) + 1) * (N + 2) ≤ K.Q ^ 59 := by
    have h₁ : Fintype.card (partition_block dep) + 1 ≤ K.Q ^ 16 := by
      have := hN.hundred_times_pow_Q_le_pow_Q_nat (i := 15) (j := 16) (by norm_num)
      have := hN.q_pow_ge_one_nat 15
      omega
    calc (Fintype.card (partition_block dep) + 1) * (N + 2) ≤ K.Q ^ 16 * K.Q ^ 21 := Nat.mul_le_mul h₁ size_bound_2
      _ = K.Q ^ 37 := by rw [← pow_add]
      _ ≤ K.Q ^ 59 := Nat.pow_le_pow_right (by have := hN.q_lower_bound; omega) (by norm_num)
  have c_le_pow : Fintype.card (partition_block dep) * (N + 2) ≤ K.Q ^ 60 :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans
      (h_card_bound_13.trans (Nat.pow_le_pow_right (by have := hN.q_lower_bound; omega) (by norm_num)))
  let r : partition_block dep → ℕ := fun b => ⌊(N : ℝ) * t b⌋₊
  have hr : ∀ b, r b ≤ N := fun b => by
    have h : ((r b : ℕ) : ℝ) ≤ N :=
      (Nat.floor_le (by positivity)).trans
        (mul_le_of_le_one_right h_pos_n.le (by exact_mod_cast ht b))
    exact_mod_cast h
  have hx : ∀ b, K.circuit_decomposition_def a.F (K.prodLift_x (is_norm_on_R2 dep)) (G.wt dep 0 (Pi.single b 1)) (V.x 0 (Pi.single b 1))
      (K.scaled_lambda 60) 100 1 := fun b =>
    (V.rep 0 (Pi.single b 1) fun β => ⟨by simp, by by_cases h : β = b <;> simp [h]⟩).2.1
  obtain ⟨y, hy, reduce_polynomial_identity_to_S⟩ := main_approximation_existence_main_estimates_and_descent hR hw (fun b => V.x 0 (Pi.single b 1)) r N
    (K.scaled_lambda 60) (hN.w_pos 60).le hx hr Finset.univ (by rw [Finset.card_univ]; exact c_le_pow)
  refine ⟨(N : ℝ≥0)⁻¹ • y, ?_, fun S hS' => ?_⟩
  ·
    have hxt : K.circuit_decomposition_def a.F (K.prodLift_x (is_norm_on_R2 dep)) (G.wt dep 0 t) (V.x 0 t) (K.scaled_lambda 60) 100 1 :=
      (V.rep 0 t fun β => ⟨by simp, ht β⟩).2.1
    have h_descent_approx := hR.smul _ _ _ _ _ N hxt
    have flat_case_split : K.S.good_tuple_structure_truncated_gauge_approximation a.F ((10 : ℕ) * K.π) :=
      ((h_sieve_axioms K hN).2 a.F a.canonical_lift_to_function a.indexed_family_indep mem_adjoin_inverse_eval).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hd := (prop_i_approx_dist K hN a.F _ _ _ _ _ _ _ _ _ _ _ flat_case_split h_descent_approx hy (by norm_num) (by norm_num)
      (by rw [Finset.card_univ]; nlinarith)).1
    have hdist := (abs_sub_le_iff.1 hd).1
    have hgd := (quad_form_bound K.S ((N : ℝ≥0) • G.wt dep 0 t)
      (G.wt dep 0 fun b => if b ∈ Finset.univ then (r b : ℝ≥0) else 0)).1
    simp only [Finset.mem_univ, ite_true] at hgd
    have hsum : ∑ α : is_norm_on_R2 dep, (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
        (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤ K.Q ^ 15 := by
      refine le_trans (Finset.sum_le_sum fun α _ =>
        pow_le_one₀ (Finset.sum_nonneg fun j _ => abs_nonneg _)
        (floor_approximation_error_bound N t α)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact_mod_cast mem_adjoin_inverse_eval
    set u := K.scaled_lambda 10 with hu
    have hu1 : 1 ≤ u := hN.w_ge_one_bounded (by norm_num)
    have is_homogeneous : K.lam = (K.Q : ℝ) ^ 10 * u := by
      rw [hN.pow_Q_shift (a := 10) (i := 0) (j := 10) rfl, growth_data_sorting_network_permutation_bounds.parameter_bounds_structure.zero_index_equals_lambda]
    have kernel_dist_bound : weighted_distance K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ≤
        (K.Q : ℝ) ^ 18 * u := by
      have hM : 0 ≤ (K.Q : ℝ) ^ 18 * u := by positivity
      have hsq : weighted_distance K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) ^ 2 ≤
          ((K.Q : ℝ) ^ 18 * u) ^ 2 := by
        refine hgd.trans ?_
        have hk := hN.n_kappa_le_Q_lam_sq
        have h₁ : (n : ℝ) * K.S.κ * ∑ α : is_norm_on_R2 dep,
            (∑ j : Fin n, |((((N : ℝ≥0) • G.wt dep 0 t) (α, j) : ℝ≥0) : ℝ) -
            (G.wt dep 0 (fun b => ((⌊(N : ℝ) * t b⌋₊ : ℕ) : ℝ≥0)) (α, j) : ℝ)|) ^ 2 ≤
            2 / 5 * K.Q * K.lam ^ 2 * (K.Q : ℝ) ^ 15 :=
          mul_le_mul hk hsum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        refine h₁.trans ?_
        rw [is_homogeneous]
        have hQ := hN.Q_pos
        have : 2 / 5 * (K.Q : ℝ) * ((K.Q : ℝ) ^ 10 * u) ^ 2 * (K.Q : ℝ) ^ 15 =
            2 / 5 * ((K.Q : ℝ) ^ 36 * u ^ 2) := by ring
        rw [this]
        have : ((K.Q : ℝ) ^ 18 * u) ^ 2 = (K.Q : ℝ) ^ 36 * u ^ 2 := by ring
        rw [this]
        have : 0 ≤ (K.Q : ℝ) ^ 36 * u ^ 2 := by positivity
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.1 hsq).trans_eq (abs_of_nonneg hM))
    have h_scaled_lambda_eq_2 : (N : ℝ) * K.scaled_lambda 60 = K.scaled_lambda 40 := by
      rw [card_def_2, Nat.cast_pow]
      exact hN.pow_Q_shift (a := 20) rfl
    have power_shift_eq : (K.Q : ℝ) ^ 15 * K.scaled_lambda 40 = K.scaled_lambda 25 := hN.pow_Q_shift (a := 15) rfl
    have h_card_bound_12 : (Fintype.card (partition_block dep) : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast h_partition_card
    have hE : ((Finset.univ : Finset (partition_block dep)).card : ℝ) * (N * K.scaled_lambda 60 + 1) ≤
        K.scaled_lambda 25 + (K.Q : ℝ) ^ 15 := by
      rw [Finset.card_univ, h_scaled_lambda_eq_2, ← power_shift_eq]
      have := mul_le_mul_of_nonneg_right h_card_bound_12 (by linarith [hN.w_pos 40] : (0 : ℝ) ≤ K.scaled_lambda 40 + 1)
      linarith
    have h_bound_28 : K.scaled_lambda 40 ≤ u := hN.w_antitone (by norm_num)
    have linear_bound_sq : K.scaled_lambda 25 ≤ u := hN.w_antitone (by norm_num)
    have q_pow_ge_one_2 : 1 ≤ (K.Q : ℝ) ^ 15 := hN.q_pow_ge_one 15
    have hA : 100 * ((K.Q : ℝ) ^ 18 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.hundred_times_pow_Q_le_pow_Q (i := 18) (j := 20) (by norm_num)
      nlinarith
    have hB : 100 * ((K.Q : ℝ) ^ 15 * u) ≤ (K.Q : ℝ) ^ 20 * u := by
      have := hN.hundred_times_pow_Q_le_pow_Q (i := 15) (j := 20) (by norm_num)
      nlinarith
    have hC : (K.Q : ℝ) ^ 15 ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_right (by linarith) hu1
    have h_obtain_mid : dist ((N : ℝ≥0) • V.x 0 t) y ≤ (K.Q : ℝ) ^ 20 * u := by
      have hD : u ≤ (K.Q : ℝ) ^ 15 * u := le_mul_of_one_le_left (by linarith) q_pow_ge_one_2
      have log_dist_bound : dist ((N : ℝ≥0) • V.x 0 t) y ≤
          weighted_distance K.S ((N : ℝ≥0) • G.wt dep 0 t) (G.wt dep 0 fun b => (r b : ℝ≥0)) +
          ((N : ℝ) * K.scaled_lambda 60 + ((Finset.univ : Finset (partition_block dep)).card : ℝ) * (N * K.scaled_lambda 60 + 1) +
            1) := by
        simp only [Finset.mem_univ, ite_true] at hdist
        linarith
      rw [h_scaled_lambda_eq_2] at log_dist_bound
      rw [h_scaled_lambda_eq_2] at hE
      linarith
    have hx0 : V.x 0 t = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • V.x 0 t) := by
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by omega) : (N : ℝ≥0) ≠ 0), one_smul]
    rw [hx0, normed_smul_metric_space.dist_smul_eq_smul_dist_normed_cone_structure, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ h_pos_n]
    have h_reduction_bound : (N : ℝ) = (K.Q : ℝ) ^ 20 := by rw [card_def_2, Nat.cast_pow]
    rw [h_reduction_bound]
    exact h_obtain_mid
  ·
    refine step_zero_le_scaled _ _ (reduce_polynomial_identity_to_S S fun b _ => ?_)
    have h := hS' b
    have complex_sign_to_zmod2 : V.val ⟨0, 0, Pi.single b 1, 0⟩ =
        (V.x 0 (Pi.single b 1)).step (V.tag_of 0 (Pi.single b 1) 0) := by
      change A.act_on_subgroup (a.mv 0) _ = _
      rw [a.action_fixes_zero]
      exact A.base_tag_true.one Unit _
    rw [complex_sign_to_zmod2] at h
    have hl : (0 : ℝ) ≤ (V.tag_of 0 (Pi.single b 1) 0 : ℝ) := by
      have := (V.shift_join 0 (Pi.single b 1) 0).1
      simpa using this
    exact h.trans ((V.x 0 (Pi.single b 1)).anti hl)

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

end

end
