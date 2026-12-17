import Proofs.sieve_bilinear_axioms
import Proofs.q_power_monotonicity

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open bounded_height_framework.E.scale_params (indicator_nonneg_real canonical_choice)
open bounded_height_framework.E (integer_valued_function twisted_all_steps_in_complement transformed_process)
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space
open bounded_height_framework.G (partition_block is_norm_on_R2)

namespace dependency_structure

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : valuation_system_axioms A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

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

theorem r0_lower_bound (hN : K.arithmetic_intersection_structure) {i : ℕ} (h : 2 * K.x ≤ i * K.L) : K.r₀ ≤ i :=
  Nat.ceil_le.2 ((div_le_iff₀ hN.L_pos).2 h)

theorem top_upper_bound_threshold_count_coefficient_bounds (hN : K.arithmetic_intersection_structure) (hτ : ∀ l, τ l ≤ 1) (l : ι) : top K τ l ≤ K.Q ^ 13 + 1 := by
  refine max_le (tau_length_upper_bound (hτ l)) ((r0_lower_bound hN ?_).trans (Nat.le_succ _))
  rw [valuation_system_axioms.L, Nat.cast_pow, mul_div_cancel₀ _ (hN.q_pow_pos 13).ne']
  linarith [hN.flat.2, hN.root_in_subfield.2.2.2.2.2]

theorem top_is_succ (l : ι) : ∃ c, top K τ l = c + 1 :=
  Nat.exists_eq_succ_of_ne_zero ((Nat.succ_pos _).trans_le (le_max_left _ _)).ne'

theorem shift_base_is_origin (β : partition_block dep) : lift_to_extended_index K dep τ (β, false) = .inl (β, 0) := by
  obtain ⟨c, hc⟩ := top_is_succ (K := K) (τ := τ) (G.partition_block.fst_2 β)
  show index_split_def K dep τ β (top K τ (G.partition_block.fst_2 β)) = _
  rw [hc, index_split_def, hc, Nat.sub_self]
  rfl

theorem ne_inr (β β' : partition_block dep) : ∀ i, index_split_def K dep τ β i ≠ .inr (β', true)
  | 0 => by simp [index_split_def]
  | _ + 1 => by simp [index_split_def]

section
variable (hT : ∀ l, top K τ l ≤ K.Q ^ 13 + 1)
include hT

theorem succ_case (β : partition_block dep) (i : ℕ) :
    index_split_def K dep τ β (i + 1) = .inl (β, ⟨top K τ (G.partition_block.fst_2 β) - (i + 1), by have := hT (G.partition_block.fst_2 β); omega⟩) :=
  congrArg (fun k => Sum.inl (β, k)) (Fin.ext (Nat.mod_eq_of_lt (by have := hT (G.partition_block.fst_2 β); omega)))

theorem inl_characterization {β : partition_block dep} {x : index_pair_type_sieve_bilinear_intersection_axioms K dep} : ∀ {i : ℕ}, i ≤ top K τ (G.partition_block.fst_2 β) → index_split_def K dep τ β i = .inl x →
    x.1 = β ∧ 0 < i ∧ i + x.2 = top K τ (G.partition_block.fst_2 β)
  | 0, _, h => by simp [index_split_def] at h
  | i + 1, hi, h => by
    obtain rfl := Sum.inl_injective ((succ_case hT β i).symm.trans h)
    exact ⟨rfl, Nat.succ_pos _, Nat.add_sub_cancel' hi⟩

theorem index_pair_injective_threshold_count_coefficient_bounds {β β' : partition_block dep} : ∀ {i i' : ℕ}, i ≤ top K τ (G.partition_block.fst_2 β) → i' ≤ top K τ (G.partition_block.fst_2 β') →
    index_split_def K dep τ β i = index_split_def K dep τ β' i' → β = β' ∧ i = i'
  | 0, 0, _, _, h => by
    simp only [index_split_def, Sum.inr.injEq, Prod.mk.injEq] at h
    exact ⟨h.1, rfl⟩
  | _ + 1, 0, _, _, h => by simp [index_split_def] at h
  | i, i' + 1, hi, hi', h => by
    obtain ⟨rfl, -, e⟩ := inl_characterization hT hi (h.trans (succ_case hT β' i'))
    exact ⟨rfl, by dsimp only at e; omega⟩

theorem valuation_of_enumeration (β : partition_block dep) : ∀ i, i ≤ top K τ (G.partition_block.fst_2 β) → weight_function_sieve_bilinear_intersection_axioms K dep τ (index_split_def K dep τ β i) = K.bound_value + i * K.L
  | 0, _ => by simp [index_split_def, weight_function_sieve_bilinear_intersection_axioms]
  | i + 1, hi => by
    rw [succ_case hT β i]
    simp only [weight_function_sieve_bilinear_intersection_axioms, Nat.sub_sub_self hi]

theorem enumeration_matches (β : partition_block dep) :
    ∀ (i : ℕ) (j : Fin n), i ≤ top K τ (G.partition_block.fst_2 β) → coefficient_with_base K dep τ (index_split_def K dep τ β i, j) = indicator_nonneg_real (G.partition_block.snd_2 β) i j
  | 0, _, _ => rfl
  | i + 1, j, hi => by
    rw [succ_case hT β i]
    simp only [coefficient_with_base, coefficient_inl, Nat.sub_sub_self hi]
    exact if_pos (by omega)

end

theorem coefficient_at_top_index (β : partition_block dep) (j : Fin n) :
    coefficient_zero_on_inr K dep τ (lift_to_extended_index K dep τ (β, false), j) = indicator_nonneg_real (G.partition_block.snd_2 β) (top K τ (G.partition_block.fst_2 β)) j := by
  rw [shift_base_is_origin]
  exact if_pos ((Nat.succ_pos _).trans_le (le_max_left _ _))

theorem cast_to_fin {o : ℕ} (ho : o < n) (i : ℕ) : (indicator_nonneg_real (n := n) o i : Fin n → ℝ≥0) = staircase_indicator ⟨o, ho⟩ i := by
  funext j
  unfold indicator_nonneg_real staircase_indicator
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;> simp [h1, h2, Fin.ext_iff, Fin.lt_def]

theorem consecutive_relation (hS : hyperbolic_graph_data K dep τ) (β : partition_block dep) (i : ℕ) :
    interleave_condition (indicator_nonneg_real (n := n) (G.partition_block.snd_2 β) (i + 1)) (indicator_nonneg_real (G.partition_block.snd_2 β) i) := by
  have ho : G.partition_block.snd_2 β < n := lt_of_lt_of_le β.2 (hS.dep_pos_and_le_n (G.partition_block.fst_2 β)).2
  rw [cast_to_fin ho, cast_to_fin ho]
  exact staircase_interleave_condition _ i

theorem injective_threshold_count_coefficient_bounds : Function.Injective (lift_to_extended_index K dep τ) := by
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [shift_base_is_origin, shift_base_is_origin] at h
    exact congrArg (·, false) (congrArg Prod.fst (Sum.inl_injective h))
  · exact absurd h (ne_inr (K := K) β β' _)
  · exact absurd h.symm (ne_inr (K := K) β' β _)
  · change (Sum.inr (β, true) : extended_index_type_sieve_bilinear_intersection_axioms K dep) = .inr (β', true) at h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    rw [h.1]

theorem weight_function_support (ω : ι → ℝ≥0) :
    (∀ α j, coefficient_extended_true K dep τ ω (lift_to_extended_index K dep τ α, j) = coefficient_true_branch K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (lift_to_extended_index K dep τ) → coefficient_extended_true K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j
    · rw [shift_base_is_origin]
      rfl
    · rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx (Set.mem_range_self (f := lift_to_extended_index K dep τ) (β, true))).elim

theorem card_sets_bounded_by_two_Q_pow_fourteen (hN : K.arithmetic_intersection_structure) (hS : hyperbolic_graph_data K dep τ) :
    Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (is_norm_on_R2 dep) ≤ 2 * K.Q ^ 14 := by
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
  simp only [extended_index_type_sieve_bilinear_intersection_axioms, index_pair_type_sieve_bilinear_intersection_axioms, is_norm_on_R2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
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

theorem coefficient_sum_bound_three_Q_pow_thirteen (hN : K.arithmetic_intersection_structure) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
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

theorem sum_coefficients_bound (hN : K.arithmetic_intersection_structure) (hτ : ∀ l, τ l ≤ 1) (y : index_pair_type_sieve_bilinear_intersection_axioms K dep) :
    ∑ j, (coefficient_inl K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) < top K τ (G.partition_block.fst_2 y.1)
  · simp only [coefficient_inl, if_pos hc]
    exact coefficient_sum_bound_three_Q_pow_thirteen hN ((Nat.sub_le _ _).trans (top_upper_bound_threshold_count_coefficient_bounds hN hτ _))
  · simp only [coefficient_inl, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_coefficients_bound_extended (hN : K.arithmetic_intersection_structure) (hτ : ∀ l, τ l ≤ 1) :
    ∀ x : extended_index_type_sieve_bilinear_intersection_axioms K dep, ∑ j, (coefficient_with_base K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | .inl y => sum_coefficients_bound hN hτ y
  | .inr (β, false) => coefficient_sum_bound_three_Q_pow_thirteen hN (Nat.zero_le _)
  | .inr (_, true) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem sum_bound_for_elements_threshold_count_coefficient_bounds_4 (hN : K.arithmetic_intersection_structure) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0) :
    ∀ x : is_norm_on_R2 dep, ∑ j, (coefficient_true_branch K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13
  | (β, true) => by
    by_cases hc : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)
    · simp only [coefficient_true_branch, if_pos hc]
      exact coefficient_sum_bound_three_Q_pow_thirteen hN (tau_length_upper_bound (hτ _))
    · simp only [coefficient_true_branch, if_neg hc, NNReal.coe_zero, Finset.sum_const_zero]
      positivity
  | (_, false) => by
    show ∑ _j : Fin n, ((0 : ℝ≥0) : ℝ) ≤ _
    simp only [NNReal.coe_zero, Finset.sum_const_zero]
    positivity

theorem product_bound_c_times_three_Q_pow_thirteen (hN : K.arithmetic_intersection_structure) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) : (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 :=
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) :=
        mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := mul_le_mul_of_nonneg_right (by linarith [hN.q_at_least_100]) (by positivity)
    _ = (K.Q : ℝ) ^ 28 := by ring

theorem construct_instance_from_conditions (hN : K.arithmetic_intersection_structure) (hS : hyperbolic_graph_data K dep τ) : dependency_structure K dep τ where
  ideal_span_implies_ker_membership _ := tau_length_two_sided_bound (hS.tau _)
  top_mem l := ⟨le_max_left _ _, le_max_right _ _, top_upper_bound_threshold_count_coefficient_bounds hN hS.tau l, fun h =>
    max_eq_left (r0_lower_bound hN (by linarith [hN.root_in_subfield.2.2.2.2.2]))⟩
  successor_map_injective _ _ _ _ hi hi' h := index_pair_injective_threshold_count_coefficient_bounds (top_upper_bound_threshold_count_coefficient_bounds hN hS.tau) hi hi' h
  h_no_split_inr β β' i := ne_inr β β' i
  h_index_split_inl x hx := by
    obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_ne_zero_of_lt hx)
    rw [hc, succ_case (top_upper_bound_threshold_count_coefficient_bounds hN hS.tau)]
    exact congrArg (fun k => Sum.inl (x.1, k)) (Fin.ext (by dsimp only; omega))
  h_index_split _ _ _ hi h := inl_characterization (top_upper_bound_threshold_count_coefficient_bounds hN hS.tau) hi h
  weight_formula β i hi := valuation_of_enumeration (top_upper_bound_threshold_count_coefficient_bounds hN hS.tau) β i hi
  coeff_weight_eq β i j hi := enumeration_matches (top_upper_bound_threshold_count_coefficient_bounds hN hS.tau) β i j hi
  opaque_zero_le β j := coefficient_at_top_index β j
  false_true_indicator_interleave β i := consecutive_relation hS β i
  kind := ⟨fun
    | _, 0, _ => rfl
    | β, i + 1, hi => by
      rw [succ_case (top_upper_bound_threshold_count_coefficient_bounds hN hS.tau)]
      exact decide_eq_true (Nat.sub_ne_zero_of_lt hi), fun
    | (β, false) => by
      rw [shift_base_is_origin]
      rfl
    | (_, true) => rfl⟩
  fin3_embedding_injective := injective_threshold_count_coefficient_bounds
  coeff_extended_eq_true ω := weight_function_support ω
  card := by
    obtain ⟨h1, h2, h3⟩ := card_sets_bounded_by_two_Q_pow_fourteen hN hS
    have h_pow_le_3 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 := by
      calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [hN.q_lower_bound])
        _ = K.Q ^ 15 := by ring
    exact ⟨h1.trans h_pow_le_3, h2.trans h_pow_le_3, h3.trans h_pow_le_3⟩
  size x := by
    have hzs := hN.root_in_subfield
    have left_kernel_of_one_minus_eps : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hN.j_positive.le (hN.q_pow_pos 12).le
    have hW : K.growth_rate_param ≤ K.bound_value := by linarith [hzs.1, hzs.2.2.2.1]
    match x with
    | .inl y =>
      refine ⟨.inr ⟨_, (Nat.sub_le _ _).trans (top_upper_bound_threshold_count_coefficient_bounds hN hS.tau _), fun h => ?_, rfl⟩,
        hW.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hN.L_pos.le))⟩
      rw [not_not.1 (of_decide_eq_false h)]
      exact le_max_right _ _
    | .inr (_, false) => exact ⟨.inr ⟨0, Nat.zero_le _, nofun, (by simp : K.bound_value = K.bound_value + (0 : ℕ) * K.L)⟩, hW⟩
    | .inr (_, true) => exact ⟨.inl ⟨rfl, rfl⟩, le_refl _⟩
  sum := by
    obtain ⟨hI, hY, mem_adjoin_inverse_eval⟩ := card_sets_bounded_by_two_Q_pow_fourteen hN hS
    refine ⟨?_, ?_, fun ω => ?_⟩
    · exact (double_sum_bound_by_card_times_M _ _ (sum_coefficients_bound hN hS.tau)).trans (product_bound_c_times_three_Q_pow_thirteen hN hY)
    · exact (double_sum_bound_by_card_times_M _ _ (sum_coefficients_bound_extended hN hS.tau)).trans (product_bound_c_times_three_Q_pow_thirteen hN hI)
    · exact (double_sum_bound_by_card_times_M _ _ (sum_bound_for_elements_threshold_count_coefficient_bounds_4 hN hS.tau ω)).trans (product_bound_c_times_three_Q_pow_thirteen hN mem_adjoin_inverse_eval)

end dependency_structure

theorem filtration_step_properties_holds : prop_alias_filtration_step_properties := by
  intro _ _ _ _ _ _ _ _ hN hS
  exact dependency_structure.construct_instance_from_conditions hN hS

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
