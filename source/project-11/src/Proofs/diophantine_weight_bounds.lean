import Proofs.diophantine_index_construction
import Proofs.decaying_lambda_sequence

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

omit [DecidableEq ι] [Fintype ι] in
private theorem weight_upper_bound_diophantine_approximation_construction {l : ι} (hτ : τ l ≤ 1) : degree_bound_diophantine_approximation_construction K τ l ≤ K.Q ^ 13 + 1 := by
  have h : (τ l : ℝ) * (K.Q : ℝ) ^ 13 ≤ ((K.Q ^ 13 : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hτ)
  exact Nat.succ_le_succ (Nat.ceil_le.2 h)

omit [DecidableEq ι] in
theorem weight_two_sided_bounds (hs : valid_dependency_structure K dep τ) (l : ι) :
    1 ≤ degree_bound_diophantine_approximation_construction K τ l ∧ degree_bound_diophantine_approximation_construction K τ l ≤ K.Q ^ 13 + 1 ∧
      τ l * (K.Q : ℝ) ^ 13 + 1 ≤ degree_bound_diophantine_approximation_construction K τ l ∧ degree_bound_diophantine_approximation_construction K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2 := by
  have hx : 0 ≤ (τ l : ℝ) * (K.Q : ℝ) ^ 13 := by positivity
  refine ⟨Nat.succ_pos _, weight_upper_bound_diophantine_approximation_construction (hs.tau_le_one l), ?_, ?_⟩ <;>
    simp only [degree_bound_diophantine_approximation_construction, Nat.cast_add, Nat.cast_one]
  · linarith [Nat.le_ceil ((τ l : ℝ) * (K.Q : ℝ) ^ 13)]
  · linarith [Nat.ceil_lt_add_one hx]

omit [DecidableEq ι] [Fintype ι] in
private theorem successor_inl_for_small_index (β : partition_block dep) {i : ℕ} (hi : i ≤ K.Q ^ 13) :
    index_split_def K dep β (i + 1) = .inl (β, ⟨i, Nat.lt_succ_of_le hi⟩) := by
  simp only [index_split_def, Sum.inl.injEq, Prod.mk.injEq, true_and]
  exact Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi))

omit [DecidableEq ι] [Fintype ι] in
theorem successor_map_injective {β β' : partition_block dep} {i i' : ℕ} (hi : i ≤ K.Q ^ 13 + 1) (hi' : i' ≤ K.Q ^ 13 + 1)
    (he : index_split_def K dep β i = index_split_def K dep β' i') : β = β' ∧ i = i' := by
  rcases i with _ | i <;> rcases i' with _ | i'
  · simpa [index_split_def] using he
  · simp [index_split_def] at he
  · simp [index_split_def] at he
  · rw [successor_inl_for_small_index β (by omega), successor_inl_for_small_index β' (by omega)] at he
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
    exact ⟨he.1, by rw [he.2]⟩

omit [DecidableEq ι] [Fintype ι] in
theorem successor_never_inr (β β' : partition_block dep) (i : ℕ) : index_split_def K dep β i ≠ .inr (β', true) := by
  cases i <;> simp [index_split_def]

omit [DecidableEq ι] [Fintype ι] in
theorem successor_of_element_inl (x : index_type_with_power K dep) : index_split_def K dep x.1 ((x.2 : ℕ) + 1) = .inl x :=
  successor_inl_for_small_index x.1 (Nat.le_of_lt_succ x.2.2)

omit [DecidableEq ι] [Fintype ι] in
theorem weight_linear_in_index (β : partition_block dep) {i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    node_weight_diophantine_approximation_construction K dep (index_split_def K dep β i) = K.scale_param_2 + i * K.scaled_J_constant := by
  cases i with
  | zero => simp [index_split_def, node_weight_diophantine_approximation_construction]
  | succ i =>
    rw [successor_inl_for_small_index β (by omega)]
    rfl

omit [DecidableEq ι] in
theorem coordinate_formula_via_successor (hs : valid_dependency_structure K dep τ) (β : partition_block dep) {i : ℕ}
    (hi : i ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)) (j : Fin n) :
    root_weighted_coefficient K dep τ (index_split_def K dep β i, j) = indicator_nnr (G.partition_block.snd_2 β) i j := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [successor_inl_for_small_index β (Nat.le_of_succ_le_succ (hi.trans (weight_upper_bound_diophantine_approximation_construction (hs.tau_le_one _))))]
    exact ite_eq_left hi

omit [DecidableEq ι] [Fintype ι] in
private theorem false_case_index_bound (hτ : ∀ l, τ l ≤ 1) (β : partition_block dep) :
    ∃ i : Fin (K.Q ^ 13 + 1), degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) = (i : ℕ) + 1 ∧
      promote_node K dep τ (β, false) = .inl (β, i) := by
  have h := weight_upper_bound_diophantine_approximation_construction (K := K) (hτ (G.partition_block.fst_2 β))
  exact ⟨⟨_, Nat.lt_of_succ_le h⟩, rfl, successor_inl_for_small_index β (Nat.le_of_succ_le_succ h)⟩

omit [DecidableEq ι] [Fintype ι] in
@[simp] private theorem true_case_is_inr (β : partition_block dep) :
    promote_node K dep τ (β, true) = .inr (β, true) := rfl

omit [DecidableEq ι] in
theorem false_case_composition (hs : valid_dependency_structure K dep τ) (β : partition_block dep) (j : Fin n) :
    full_weighted_coefficient K dep τ (promote_node K dep τ (β, false), j) =
      indicator_nnr (G.partition_block.snd_2 β) (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)) j := by
  obtain ⟨i, hi, hf⟩ := false_case_index_bound (K := K) hs.tau_le_one β
  rw [hf, hi]
  exact ite_eq_left hi.ge

omit [DecidableEq ι] [Fintype ι] in
private theorem coeq_x {o : ℕ} (ho : o < n) (i : ℕ) :
    (indicator_nnr (n := n) o i : Fin n → ℝ≥0) = staircase_indicator ⟨o, ho⟩ i := by
  funext j
  unfold indicator_nnr staircase_indicator
  by_cases h1 : (j : ℕ) = o <;> by_cases h2 : (j : ℕ) < o <;>
    simp [h1, h2, Fin.ext_iff, Fin.lt_def]

omit [DecidableEq ι] in
theorem consecutive_values_ordered (hs : valid_dependency_structure K dep τ) (β : partition_block dep) (i : ℕ) :
    interleave_condition (indicator_nnr (n := n) (G.partition_block.snd_2 β) (i + 1)) (indicator_nnr (G.partition_block.snd_2 β) i) := by
  have ho : G.partition_block.snd_2 β < n := lt_of_lt_of_le β.2 (hs.dep_pos_le_n (G.partition_block.fst_2 β)).2
  rw [coeq_x ho, coeq_x ho]
  exact staircase_interleave_condition _ i

omit [DecidableEq ι] in
theorem encoding_map_injective_diophantine_approximation_construction (hs : valid_dependency_structure K dep τ) : Function.Injective (promote_node K dep τ) := by
  have hr := fun l => weight_upper_bound_diophantine_approximation_construction (K := K) (hs.tau_le_one l)
  rintro ⟨β, _ | _⟩ ⟨β', _ | _⟩ h
  · rw [(successor_map_injective (hr _) (hr _) h).1]
  · exact (successor_never_inr β β' (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)) h).elim
  · exact (successor_never_inr β' β (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β')) h.symm).elim
  · simp only [true_case_is_inr, Sum.inr.injEq, Prod.mk.injEq, and_true] at h
    rw [h]

omit [DecidableEq ι] [Fintype ι] in
theorem weight_extension_property (ω : ι → ℝ≥0) :
    (∀ α j, extended_weighted_coefficient K dep τ ω (promote_node K dep τ α, j) = terminal_weighted_coefficient K dep τ ω (α, j)) ∧
      ∀ x, x.1 ∉ Set.range (promote_node K dep τ) → extended_weighted_coefficient K dep τ ω x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨β, _ | _⟩ j <;> rfl
  · rintro ⟨x | ⟨β, _ | _⟩, j⟩ hx
    · rfl
    · rfl
    · exact (hx ⟨(β, true), rfl⟩).elim

omit [DecidableEq ι] in
private theorem card_bound_2Q14 (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) :
    Fintype.card (extended_index_type_diophantine_approximation_construction K dep) ≤ 2 * K.Q ^ 14 ∧
      Fintype.card (index_type_with_power K dep) ≤ 2 * K.Q ^ 14 ∧ Fintype.card (is_norm_on_R2 dep) ≤ 2 * K.Q ^ 14 := by
  have h13 : K.Q ^ 13 + 3 ≤ 2 * K.Q ^ 13 := by
    have := h.Q_pow_gap_exceeds_100_nat (i := 0) (j := 13) (by norm_num)
    rw [pow_zero] at this
    omega
  have key : Fintype.card (partition_block dep) * (K.Q ^ 13 + 3) ≤ 2 * K.Q ^ 14 :=
    calc Fintype.card (partition_block dep) * (K.Q ^ 13 + 3) ≤ K.Q * (2 * K.Q ^ 13) :=
          Nat.mul_le_mul hs.partition_card_le h13
      _ = 2 * K.Q ^ 14 := by ring
  simp only [extended_index_type_diophantine_approximation_construction, index_type_with_power, is_norm_on_R2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool]
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [key, Nat.zero_le (Fintype.card (partition_block dep))]

omit [DecidableEq ι] in
theorem card_bound_Q15 (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) :
    Fintype.card (extended_index_type_diophantine_approximation_construction K dep) ≤ K.Q ^ 15 ∧ Fintype.card (index_type_with_power K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (is_norm_on_R2 dep) ≤ K.Q ^ 15 := by
  obtain ⟨h1, h2, h3⟩ := card_bound_2Q14 h hs
  have h_pow_le_2 : 2 * K.Q ^ 14 ≤ K.Q ^ 15 :=
    calc 2 * K.Q ^ 14 ≤ K.Q * K.Q ^ 14 := Nat.mul_le_mul_right _ (by linarith [h.q_lower_bound])
      _ = K.Q ^ 15 := by ring
  exact ⟨h1.trans h_pow_le_2, h2.trans h_pow_le_2, h3.trans h_pow_le_2⟩

omit [DecidableEq ι] [Fintype ι] in
theorem level_size_membership (h : K.parameter_constraints_decaying_lambda_parameters) (x : extended_index_type_diophantine_approximation_construction K dep) :
    node_weight_diophantine_approximation_construction K dep x ∈ K.level.sizes ∧ K.dist_approx ≤ node_weight_diophantine_approximation_construction K dep x := by
  obtain ⟨hX, -, -, hW, -⟩ := h.good_seq_iterated_bound
  have left_kernel_of_one_minus_eps : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg h.j_positive.le (h.Q_pow_positive 12).le
  have h_ratio_le : K.dist_approx ≤ K.scale_param_2 := by linarith
  rcases x with y | ⟨β, _ | _⟩
  · refine ⟨h.selector_in_set.2 _ (Nat.succ_le_of_lt y.2.2), ?_⟩
    have : 0 ≤ (((y.2 : ℕ) + 1 : ℕ) : ℝ) * K.scaled_J_constant :=
      mul_nonneg (Nat.cast_nonneg _) h.pos_constant_q_pow_bounds_3.le
    exact h_ratio_le.trans (le_add_of_nonneg_right this)
  · refine ⟨?_, h_ratio_le⟩
    simpa [node_weight_diophantine_approximation_construction] using h.selector_in_set.2 0 (Nat.zero_le _)
  · exact ⟨h.selector_in_set.1, le_rfl⟩

private theorem entry_bound_diophantine_approximation_construction (o i : ℕ) (j : Fin n) :
    (indicator_nnr o i j : ℝ) ≤ (if (j : ℕ) = o then (i : ℝ) else 0) + 1 := by
  unfold indicator_nnr
  split_ifs <;> simp

private theorem sum_bound_diophantine_approximation_construction (o i : ℕ) : ∑ j : Fin n, (indicator_nnr o i j : ℝ) ≤ i + n :=
  calc ∑ j : Fin n, (indicator_nnr o i j : ℝ)
      ≤ ∑ j : Fin n, ((if (j : ℕ) = o then (i : ℝ) else 0) + 1) :=
        Finset.sum_le_sum fun j _ => entry_bound_diophantine_approximation_construction o i j
    _ = (if o ∈ Finset.range n then (i : ℝ) else 0) + n := by
        rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun k => if k = o then (i : ℝ)
          else 0) n, Finset.sum_ite_eq']
        simp
    _ ≤ i + n := by split_ifs <;> simp

private theorem row_sum_Q13_bound (h : K.parameter_constraints_decaying_lambda_parameters) {o i : ℕ} (hi : i ≤ K.Q ^ 13 + 1) :
    ∑ j : Fin n, (indicator_nnr o i j : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  have h1 := sum_bound_diophantine_approximation_construction (n := n) o i
  have h2 : (i : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hi
  have h3 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 13 := by
    simpa using h.Q_pow_monotone (i := 1) (j := 13) (by norm_num)
  linarith [h.Q_geq_n, h.Q_pow_ge_one 13]

private theorem double_sum_card_bound {σ : Type} [Fintype σ] (f : σ × Fin n → ℝ≥0) (M : ℝ)
    (h : ∀ y, ∑ j, (f (y, j) : ℝ) ≤ M) : ∑ x, (f x : ℝ) ≤ Fintype.card σ * M := by
  rw [Fintype.sum_prod_type]
  simpa using Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => h y

omit [DecidableEq ι] [Fintype ι] in
private theorem row_sum_bound_diophantine_approximation_construction_3 (h : K.parameter_constraints_decaying_lambda_parameters) (y : index_type_with_power K dep) :
    ∑ j, (truncated_coefficient_diophantine_approximation_construction K dep τ (y, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  by_cases hc : (y.2 : ℕ) + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 y.1)
  · simpa only [truncated_coefficient_diophantine_approximation_construction, hc, ↓reduceIte] using
      row_sum_Q13_bound h (Nat.succ_le_of_lt y.2.2)
  · simp [truncated_coefficient_diophantine_approximation_construction, hc]

omit [DecidableEq ι] [Fintype ι] in
private theorem row_sum_bound_diophantine_approximation_construction_4 (h : K.parameter_constraints_decaying_lambda_parameters) (x : extended_index_type_diophantine_approximation_construction K dep) :
    ∑ j, (root_weighted_coefficient K dep τ (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with y | ⟨β, _ | _⟩
  · exact row_sum_bound_diophantine_approximation_construction_3 h y
  · exact row_sum_Q13_bound h (Nat.zero_le _)
  · simp [root_weighted_coefficient]

omit [DecidableEq ι] [Fintype ι] in
private theorem sum_bounded_by_three_Q_pow_13 (h : K.parameter_constraints_decaying_lambda_parameters) (hτ : ∀ l, τ l ≤ 1) (ω : ι → ℝ≥0)
    (x : is_norm_on_R2 dep) : ∑ j, (terminal_weighted_coefficient K dep τ ω (x, j) : ℝ) ≤ 3 * (K.Q : ℝ) ^ 13 := by
  rcases x with ⟨β, _ | _⟩
  · simp [terminal_weighted_coefficient]
  · by_cases hc : ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β)
    · simpa only [terminal_weighted_coefficient, hc, ↓reduceIte] using
        row_sum_Q13_bound h (weight_upper_bound_diophantine_approximation_construction (hτ _))
    · simp [terminal_weighted_coefficient, hc]

private theorem epsilon_sum_bound (h : K.parameter_constraints_decaying_lambda_parameters) {c : ℕ} (hc : c ≤ 2 * K.Q ^ 14) :
    (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ (K.Q : ℝ) ^ 28 := by
  have hc' : (c : ℝ) ≤ 2 * (K.Q : ℝ) ^ 14 := by exact_mod_cast hc
  calc (c : ℝ) * (3 * (K.Q : ℝ) ^ 13) ≤ 2 * (K.Q : ℝ) ^ 14 * (3 * (K.Q : ℝ) ^ 13) := by gcongr
    _ = 6 * (K.Q : ℝ) ^ 27 := by ring
    _ ≤ K.Q * (K.Q : ℝ) ^ 27 := by gcongr; linarith [h.Q_lower_bound_100]
    _ = (K.Q : ℝ) ^ 28 := by ring

omit [DecidableEq ι] in
theorem three_sums_bounded_by_Q28 (h : K.parameter_constraints_decaying_lambda_parameters) (hs : valid_dependency_structure K dep τ) :
    ∑ x, (truncated_coefficient_diophantine_approximation_construction K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∑ x, (root_weighted_coefficient K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
      ∀ ω, ∑ x, (terminal_weighted_coefficient K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28 := by
  obtain ⟨hI, hY, hN⟩ := card_bound_2Q14 h hs
  exact ⟨(double_sum_card_bound _ _ (row_sum_bound_diophantine_approximation_construction_3 h)).trans (epsilon_sum_bound h hY),
    (double_sum_card_bound _ _ (row_sum_bound_diophantine_approximation_construction_4 h)).trans (epsilon_sum_bound h hI),
    fun ω => (double_sum_card_bound _ _ (sum_bounded_by_three_Q_pow_13 h hs.tau_le_one ω)).trans
      (epsilon_sum_bound h hN)⟩

private theorem inr_decomposition_diophantine_approximation_construction (y : ι → ℤ) (v : extended_index_type_diophantine_approximation_construction K dep → ℤ) (β : partition_block dep) :
    lifted_operator_y K dep y v (.inr (β, false)) =
      v (.inr (β, false)) + y (G.partition_block.fst_2 β) * v (.inr (β, true)) := by
  simp [lifted_operator_y, tree_update_map]

theorem compose_eq_G (hs : valid_dependency_structure K dep τ) (z : ι → ℤ)
    (v : extended_index_type_diophantine_approximation_construction K dep → ℤ) :
    lifted_operator_z K dep τ z v ∘ promote_node K dep τ = G.step_update dep z (v ∘ promote_node K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · have hinj : ∀ b : partition_block dep, promote_node K dep τ (b, false) = promote_node K dep τ (β, false) ↔ b = β :=
      fun b => ⟨fun h => by simpa using encoding_map_injective_diophantine_approximation_construction hs h, fun h => h ▸ rfl⟩
    simp [lifted_operator_z, tree_update_map, hinj, G.step_update]
  · have kernel_nonzero : ∀ b : partition_block dep, promote_node K dep τ (b, false) ≠ .inr (β, true) := fun b => by
      obtain ⟨i, -, hb⟩ := false_case_index_bound (K := K) hs.tau_le_one b
      rw [hb]
      exact Sum.inl_ne_inr
    simp [lifted_operator_z, tree_update_map, G.step_update, kernel_nonzero]

theorem inl_equals_v (y : ι → ℤ) (v : extended_index_type_diophantine_approximation_construction K dep → ℤ) (x : index_type_with_power K dep) :
    lifted_operator_y K dep y v (.inl x) = v (.inl x) := by
  simp [lifted_operator_y, tree_update_map]

theorem compose_identity (hs : valid_dependency_structure K dep τ) (u : ℤ) (y : ι → ℤ)
    (v : extended_index_type_diophantine_approximation_construction K dep → ℤ) :
    g_interpolation_def K dep τ u (lifted_operator_y K dep y v) ∘ promote_node K dep τ =
      G.step_update dep (fun l => y l * u ^ degree_bound_diophantine_approximation_construction K τ l) (g_interpolation_def K dep τ u v ∘ promote_node K dep τ) := by
  funext α
  rcases α with ⟨β, _ | _⟩
  · obtain ⟨i, hi, hb⟩ := false_case_index_bound (K := K) hs.tau_le_one β
    simp only [Function.comp_apply, G.step_update, smul_eq_mul, hb, true_case_is_inr, g_interpolation_def, hi, le_refl,
      ↓reduceIte, Finset.sum_range_succ', index_split_def, inl_equals_v, inr_decomposition_diophantine_approximation_construction, Nat.sub_zero]
    ring
  · simp [g_interpolation_def, lifted_operator_y, tree_update_map, G.step_update]

omit [DecidableEq ι] in
theorem exists_decomposition_at_beta (hs : valid_dependency_structure K dep τ) (u : ℤ) (β : partition_block dep) :
    ∃ f : (index_type_with_power K dep → ℤ) → ℤ, ∀ v, g_interpolation_def K dep τ u v (promote_node K dep τ (β, false)) =
      f (v ∘ Sum.inl) + u ^ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) * v (.inr (β, false)) := by
  obtain ⟨i, hi, hb⟩ := false_case_index_bound (K := K) hs.tau_le_one β
  refine ⟨fun w => ∑ k ∈ Finset.range ((i : ℕ) + 1),
    u ^ ((i : ℕ) + 1 - (k + 1)) * w (β, Fin.ofNat _ k), fun v => ?_⟩
  simp only [hb, g_interpolation_def, hi, le_refl, ↓reduceIte, Finset.sum_range_succ', index_split_def, Nat.sub_zero,
    Function.comp_apply]

end multivariate_polynomial_homogeneous.scale_params
