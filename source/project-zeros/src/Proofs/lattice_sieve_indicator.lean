module
public import Proofs.threshold_sieve_construction
public import Proofs.additive_combinatorics_sieve_11

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

variable {g : Parameters} {i₀ kl uniform_zero_bound m : ℕ}

private theorem g_fiber_injective {g : Parameters} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.pairing_map i) (h' : μ ∈ g.pairing_map i') :
    i = i' := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.pairing_map a → μ ∈ g.pairing_map b → False := by
    intro a b hab ha hb
    simp only [Parameters.pairing_map, Set.mem_Ioc] at ha hb
    have hab' : ((a : ℝ) + 1) * g.η ≤ (b : ℝ) * g.η := by
      have : ((a : ℝ) + 1) ≤ b := by exact_mod_cast hab
      exact mul_le_mul_of_nonneg_right this g.h_eta_pos_4.le
    have h1 := Real.exp_le_exp.mpr hab'
    have h2 := mul_le_mul_of_nonneg_left h1 g.beta_pos_x.le
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i i' with hlt | heq | hgt
  exacts [(key hlt h h').elim, heq, (key hgt h' h).elim]

private theorem sum_concentrates_at_index {s : Finset ℕ} {h : ℕ → ℝ≥0} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.pairing_map i')
    (hz : ∀ i, μ ∉ g.pairing_map i → h i = 0) : ∑ i ∈ s, h i = if i' ∈ s then h i' else 0 := by
  split_ifs with hs
  · exact Finset.sum_eq_single_of_mem i' hs fun i _ hi => hz i fun hm => hi (g_fiber_injective hm hμ)
  · exact Finset.sum_eq_zero fun i hi => hz i fun hm => hs ((g_fiber_injective hm hμ) ▸ hi)

private theorem indicator_case_split {k row j : ℕ} {μ : ℝ} {i' : ℕ} (hμ : μ ∈ g.pairing_map i') :
    indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ =
      if i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound) ∧ ((i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)) then 1
      else 0 := by
  unfold indicator_sum_over_window
  rw [sum_concentrates_at_index hμ (fun i hi => by split_ifs <;> simp [hi])]
  by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound)
  · by_cases h2 : (i₀ ≤ i' ∧ row + j < k) ∨ (i' < i₀ ∧ j < k)
    · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩, Set.indicator_of_mem hμ]
      rfl
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

private theorem indicator_zero_outside_support_lattice_sieve_indicator_bounds {k row j : ℕ} {μ : ℝ} (hμ : ∀ i, μ ∉ g.pairing_map i) :
    indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ = 0 := by
  unfold indicator_sum_over_window
  exact Finset.sum_eq_zero fun i _ => by split_ifs <;> simp [hμ i]

private theorem indicator_binary_lattice_sieve_indicator_bounds (k row j : ℕ) (μ : ℝ) :
    indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ = 0 ∨ indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ = 1 := by
  by_cases hμ : ∃ i', μ ∈ g.pairing_map i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [indicator_case_split hi']
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]
  · push_neg at hμ
    exact Or.inl (indicator_zero_outside_support_lattice_sieve_indicator_bounds hμ)

private theorem indicator_le_one_lattice_sieve_indicator_bounds (k row j : ℕ) (μ : ℝ) : indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ ≤ 1 := by
  rcases indicator_binary_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) k row j μ with h | h <;> rw [h]
  exact zero_le_one

private theorem indicator_monotone_in_k {k k' row j j' : ℕ} (hk : k ≤ k') (hj : j' ≤ j) (μ : ℝ) :
    indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ ≤ indicator_sum_over_window g i₀ kl uniform_zero_bound k' row j' μ := by
  by_cases hμ : ∃ i', μ ∈ g.pairing_map i'
  · obtain ⟨i', hi'⟩ := hμ
    rw [indicator_case_split hi', indicator_case_split hi']
    split_ifs with h1 h2
    exacts [le_rfl, (h2 ⟨h1.1, by omega⟩).elim, zero_le, le_rfl]
  · push_neg at hμ
    rw [indicator_zero_outside_support_lattice_sieve_indicator_bounds hμ]
    exact zero_le

private theorem indicator_constant_on_partition {k row j i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.pairing_map i) (hμ' : μ' ∈ g.pairing_map i) :
    indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ = indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ' := by
  rw [indicator_case_split hμ, indicator_case_split hμ']

private theorem indicator_measurable (k row j : ℕ) : Measurable (indicator_sum_over_window g i₀ kl uniform_zero_bound k row j) := by
  unfold indicator_sum_over_window
  refine Finset.measurable_sum _ fun i _ => ?_
  by_cases hc : (i₀ ≤ i ∧ row + j < k) ∨ (i < i₀ ∧ j < k)
  · simp only [if_pos hc]
    exact measurable_one.indicator measurableSet_Ioc
  · simp only [if_neg hc]
    exact measurable_const

private theorem threshold_ratio_strictly_less_than_one (m k : ℕ) : threshold_ratio m k < 1 := by
  unfold threshold_ratio
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm' : (0 : ℝ≥0) < m := by exact_mod_cast hm
    rw [div_lt_one (by positivity)]
    have : m - k < 5 * m := by omega
    exact_mod_cast this

private theorem complement_identity_lattice_sieve_indicator_bounds (m k : ℕ) : threshold_ratio m k + (1 - threshold_ratio m k) = 1 :=
  add_tsub_cancel_of_le (threshold_ratio_strictly_less_than_one m k).le

private theorem probability_antitone_in_k {m k k' : ℕ} (hk : k ≤ k') : threshold_ratio m k' ≤ threshold_ratio m k := by
  unfold threshold_ratio
  gcongr

private theorem recursive_step_formula (d row j : ℕ) (μ : ℝ) : iterative_threshold_construction g i₀ kl uniform_zero_bound m (d + 1) row j μ =
    if row ≤ m - (d + 1) ∧ iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1 then
      threshold_ratio m (m - (d + 1)) + (1 - threshold_ratio m (m - (d + 1))) * indicator_sum_over_window g i₀ kl uniform_zero_bound (m - (d + 1)) row j μ
    else iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ := rfl

private theorem recursive_le_indicator (d row j : ℕ) (μ : ℝ) :
    iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ ≤ indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [recursive_step_formula]
    split_ifs with h
    · calc _ ≤ threshold_ratio m (m - (d + 1)) + (1 - threshold_ratio m (m - (d + 1))) * 1 := by
            gcongr; exact indicator_le_one_lattice_sieve_indicator_bounds _ _ _ _
        _ = 1 := by rw [mul_one]; exact complement_identity_lattice_sieve_indicator_bounds _ _
        _ = iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ := h.2.symm
        _ ≤ _ := ih
    · exact ih

private theorem recursive_le_one (d row j : ℕ) (μ : ℝ) : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ ≤ 1 :=
  (recursive_le_indicator d row j μ).trans (indicator_le_one_lattice_sieve_indicator_bounds _ _ _ _)

private theorem recursive_dichotomy (d row j : ℕ) (μ : ℝ) :
    iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1 ∨ iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ ≤ threshold_ratio m (m - d) := by
  induction d with
  | zero =>
    show indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ = 1 ∨ indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ ≤ threshold_ratio m (m - 0)
    rcases indicator_binary_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) m row j μ with h | h
    · right; rw [h]; exact zero_le
    · left; exact h
  | succ d ih =>
    rw [recursive_step_formula]
    split_ifs with h
    · rcases indicator_binary_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) (m - (d + 1)) row j μ with hs | hs
      · right; rw [hs, mul_zero, add_zero]
      · left; rw [hs, mul_one]; exact complement_identity_lattice_sieve_indicator_bounds _ _
    · rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (h'.trans (probability_antitone_in_k (by omega)))

private theorem eq_one_at_k_le_m_minus_d (d row j : ℕ) (μ : ℝ) {k' : ℕ} (hk' : k' ≤ m - d)
    (h : indicator_sum_over_window g i₀ kl uniform_zero_bound k' row j μ = 1) : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1 := by
  induction d with
  | zero =>
    show indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ = 1
    exact le_antisymm (indicator_le_one_lattice_sieve_indicator_bounds _ _ _ _) (h ▸ indicator_monotone_in_k (by omega) le_rfl μ)
  | succ d ih =>
    have ht := ih (by omega)
    rw [recursive_step_formula]
    split_ifs with hc
    · have hs : indicator_sum_over_window g i₀ kl uniform_zero_bound (m - (d + 1)) row j μ = 1 :=
        le_antisymm (indicator_le_one_lattice_sieve_indicator_bounds _ _ _ _) (h ▸ indicator_monotone_in_k hk' le_rfl μ)
      rw [hs, mul_one]; exact complement_identity_lattice_sieve_indicator_bounds _ _
    · exact ht

private theorem antitone_in_j_lattice_sieve_indicator_bounds (d row j : ℕ) (μ : ℝ) :
    iterative_threshold_construction g i₀ kl uniform_zero_bound m d row (j + 1) μ ≤ iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ := by
  induction d with
  | zero => exact indicator_monotone_in_k le_rfl (Nat.le_succ j) μ
  | succ d ih =>
    rw [recursive_step_formula, recursive_step_formula]
    by_cases hr : row ≤ m - (d + 1)
    · by_cases h1 : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1
      · by_cases h2 : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row (j + 1) μ = 1
        · rw [if_pos ⟨hr, h2⟩, if_pos ⟨hr, h1⟩]
          gcongr
          exact indicator_monotone_in_k le_rfl (Nat.le_succ j) μ
        · rw [if_neg (fun h => h2 h.2), if_pos ⟨hr, h1⟩]
          rcases recursive_dichotomy d row (j + 1) μ with h | h
          · exact (h2 h).elim
          · exact h.trans ((probability_antitone_in_k (by omega)).trans le_self_add)
      · have h2 : ¬ iterative_threshold_construction g i₀ kl uniform_zero_bound m d row (j + 1) μ = 1 := fun h2 =>
          h1 (le_antisymm (recursive_le_one _ _ _ _) (calc (1 : ℝ≥0) = _ := h2.symm
            _ ≤ _ := ih))
        rw [if_neg (fun h => h2 h.2), if_neg (fun h => h1 h.2)]
        exact ih
    · rw [if_neg (fun h => hr h.1), if_neg (fun h => hr h.1)]
      exact ih

private theorem measurable_lattice_sieve_indicator_bounds (d row j : ℕ) : Measurable (iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j) := by
  induction d with
  | zero => exact indicator_measurable _ _ _
  | succ d ih =>
    have hs : MeasurableSet {μ | row ≤ m - (d + 1) ∧ iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1} := by
      by_cases hr : row ≤ m - (d + 1)
      · simp only [hr, true_and]
        exact ih (measurableSet_singleton 1)
      · simp only [hr, false_and, Set.ofPred_false]
        exact MeasurableSet.empty
    have he : iterative_threshold_construction g i₀ kl uniform_zero_bound m (d + 1) row j = fun μ =>
        if row ≤ m - (d + 1) ∧ iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1 then
          threshold_ratio m (m - (d + 1)) + (1 - threshold_ratio m (m - (d + 1))) * indicator_sum_over_window g i₀ kl uniform_zero_bound (m - (d + 1)) row j μ
        else iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ := funext fun μ => recursive_step_formula d row j μ
    rw [he]
    exact Measurable.ite hs (measurable_const.add (measurable_const.mul (indicator_measurable _ _ _))) ih

private theorem constant_on_fiber_lattice_sieve_indicator_bounds (d row j : ℕ) {i : ℕ} {μ μ' : ℝ} (hμ : μ ∈ g.pairing_map i)
    (hμ' : μ' ∈ g.pairing_map i) : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ' := by
  induction d with
  | zero => exact indicator_constant_on_partition hμ hμ'
  | succ d ih => rw [recursive_step_formula, recursive_step_formula, ih, indicator_constant_on_partition hμ hμ']

private theorem indicator_closed_form {k row j i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.pairing_map i')
    (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound)) (hh : i₀ ≤ i') :
    indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ = if row + j < k then 1 else 0 := by
  rw [indicator_case_split hμ]
  by_cases h : row + j < k
  · rw [if_pos ⟨hb, Or.inl ⟨hh, h⟩⟩, if_pos h]
  · rw [if_neg h, if_neg]
    rintro ⟨-, ⟨-, h'⟩ | ⟨h', -⟩⟩ <;> omega

private theorem closed_form_lattice_sieve_indicator_bounds {i' : ℕ} {μ : ℝ} (hμ : μ ∈ g.pairing_map i') (hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound))
    (hh : i₀ ≤ i') (d row j : ℕ) :
    iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ =
      if m ≤ row + j then 0 else if m - d ≤ row + j then threshold_ratio m (row + j) else 1 := by
  induction d with
  | zero =>
    show indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ = _
    rw [indicator_closed_form hμ hb hh]
    split_ifs <;> first | rfl | omega
  | succ d ih =>
    rw [recursive_step_formula, ih]
    by_cases h0 : m ≤ row + j
    · simp [h0]
    · by_cases h1 : m - d ≤ row + j
      · have hl : threshold_ratio m (row + j) ≠ 1 := (threshold_ratio_strictly_less_than_one _ _).ne
        have h_coeff_eq_5 : m - (d + 1) ≤ row + j := by omega
        simp only [h0, h1, h_coeff_eq_5, if_false, if_true, hl, and_false]
      · have h_coeff_eq_5 : ¬ m - (d + 1) ≤ row + j ∨ m - (d + 1) = row + j := by omega
        have hr : row ≤ m - (d + 1) := by omega
        simp only [h0, h1, if_false, hr, true_and, if_true]
        rw [indicator_closed_form hμ hb hh]
        by_cases h2 : row + j < m - (d + 1)
        · rw [if_pos h2, mul_one, complement_identity_lattice_sieve_indicator_bounds, if_neg (by omega)]
        · have he : m - (d + 1) = row + j := by omega
          rw [if_neg h2, mul_zero, add_zero, if_pos (by omega), he]

theorem indicator_properties_lattice_sieve_indicator_bounds (hK : i₀ + uniform_zero_bound ≤ g.K) {n k row : ℕ} (hk : k ≤ n) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (indicator_sum_over_window g i₀ kl uniform_zero_bound k row) ∧ g.consistent_weighting (indicator_sum_over_window g i₀ kl uniform_zero_bound k row) ∧
      ∀ j μ, indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ = 0 ∨ indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ = 1 := by
  refine ⟨⟨fun j => indicator_measurable k row j, ⟨1, fun j μ => indicator_le_one_lattice_sieve_indicator_bounds k row j μ⟩,
    fun j μ => indicator_monotone_in_k le_rfl (Nat.le_succ j) μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => indicator_constant_on_partition hμ hμ', fun j μ hμ => ?_⟩, fun j μ => indicator_binary_lattice_sieve_indicator_bounds k row j μ⟩
  · by_cases hμ : ∃ i', μ ∈ g.pairing_map i'
    · obtain ⟨i', hi'⟩ := hμ
      rw [indicator_case_split hi', if_neg]
      · rfl
      · rintro ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩ <;> omega
    · push_neg at hμ
      exact indicator_zero_outside_support_lattice_sieve_indicator_bounds hμ
  · unfold indicator_sum_over_window
    refine Finset.sum_eq_zero fun i hi => ?_
    have h_dim_extension : i < g.K := by
      have := (Finset.mem_Ico.mp hi).2
      omega
    split_ifs <;> simp [hμ i h_dim_extension]

theorem properties_lattice_sieve_indicator_bounds (hK : i₀ + uniform_zero_bound ≤ g.K) {n : ℕ} (hmn : m ≤ n) (d row : ℕ) :
    additive_combinatorics_sieve.decreasing_truncated_sequence_prop n (iterative_threshold_construction g i₀ kl uniform_zero_bound m d row) ∧ g.consistent_weighting (iterative_threshold_construction g i₀ kl uniform_zero_bound m d row) ∧
      ∀ j μ, iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ ≤ indicator_sum_over_window g i₀ kl uniform_zero_bound m row j μ := by
  have hs := indicator_properties_lattice_sieve_indicator_bounds (kl := kl) (row := row) hK hmn
  refine ⟨⟨fun j => measurable_lattice_sieve_indicator_bounds d row j, ⟨1, fun j μ => recursive_le_one d row j μ⟩,
    fun j μ => antitone_in_j_lattice_sieve_indicator_bounds d row j μ, fun j hj => funext fun μ => ?_⟩,
    ⟨fun j i _ μ hμ μ' hμ' => constant_on_fiber_lattice_sieve_indicator_bounds d row j hμ hμ', fun j μ hμ => ?_⟩,
    fun j μ => recursive_le_indicator d row j μ⟩
  · exact le_antisymm ((recursive_le_indicator d row j μ).trans (le_of_eq (congrFun (hs.1.2.2.2 j hj) μ)))
      (zero_le)
  · exact le_antisymm ((recursive_le_indicator d row j μ).trans (le_of_eq (hs.2.1.2 j μ hμ))) (zero_le)

theorem recurrence_decomposition {k d row : ℕ} (factorial_divisibility_preservation : k + (d + 1) = m) (height_bound_bilinear : row ≤ k) :
    iterative_threshold_construction g i₀ kl uniform_zero_bound m d row = replace_one_with_threshold m k (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row + (1 - threshold_ratio m k) • binarize_function (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row ∧
    iterative_threshold_construction g i₀ kl uniform_zero_bound m (d + 1) row =
      replace_one_with_threshold m k (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row + (1 - threshold_ratio m k) • indicator_sum_over_window g i₀ kl uniform_zero_bound k row ∧
    (∀ j μ, indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ ≤ binarize_function (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row j μ) ∧
    (∀ j μ, replace_one_with_threshold m k (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row j μ ≤ threshold_ratio m k) ∧
    (∀ j μ, binarize_function (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row j μ ≠ 0 → replace_one_with_threshold m k (iterative_threshold_construction g i₀ kl uniform_zero_bound m d) row j μ = threshold_ratio m k) := by
  have hk : m - (d + 1) = k := by omega
  have hS : ∀ j μ, indicator_sum_over_window g i₀ kl uniform_zero_bound k row j μ = 1 → iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1 :=
    fun j μ h => eq_one_at_k_le_m_minus_d d row j μ (by omega) h
  have left_kernel_of_one_minus_eps : ∀ j μ, iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ ≠ 1 → iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ ≤ threshold_ratio m k :=
    fun j μ h => ((recursive_dichotomy d row j μ).resolve_left h).trans (probability_antitone_in_k (by omega))
  refine ⟨funext fun j => funext fun μ => ?_, funext fun j => funext fun μ => ?_, fun j μ => ?_,
    fun j μ => ?_, fun j μ h => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, replace_one_with_threshold, binarize_function]
    by_cases ht : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1
    · rw [if_pos ht, if_pos ht, mul_one, complement_identity_lattice_sieve_indicator_bounds]
      exact ht
    · rw [if_neg ht, if_neg ht, mul_zero, add_zero]
  · rw [recursive_step_formula, hk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, replace_one_with_threshold]
    by_cases ht : iterative_threshold_construction g i₀ kl uniform_zero_bound m d row j μ = 1
    · rw [if_pos ⟨height_bound_bilinear, ht⟩, if_pos ht]
    · rw [if_neg (fun h => ht h.2), if_neg ht]
      rcases indicator_binary_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) k row j μ with hs | hs
      exacts [by rw [hs, mul_zero, add_zero], (ht (hS j μ hs)).elim]
  · unfold binarize_function
    rcases indicator_binary_lattice_sieve_indicator_bounds (g := g) (i₀ := i₀) (kl := kl) (uniform_zero_bound := uniform_zero_bound) k row j μ with hs | hs
    · rw [hs]; exact zero_le
    · rw [hs, if_pos (hS j μ hs)]
  · unfold replace_one_with_threshold
    split_ifs with ht
    exacts [le_rfl, left_kernel_of_one_minus_eps j μ ht]
  · unfold binarize_function at h
    unfold replace_one_with_threshold
    split_ifs at h with ht
    · rw [if_pos ht]
    · exact absurd rfl h

theorem stabilize_when_row_lt_k {k d row : ℕ} (factorial_divisibility_preservation : k + (d + 1) = m) (height_bound_bilinear : k < row) :
    iterative_threshold_construction g i₀ kl uniform_zero_bound m (d + 1) row = iterative_threshold_construction g i₀ kl uniform_zero_bound m d row := by
  funext j μ
  rw [recursive_step_formula, if_neg (fun h => absurd h.1 (by omega))]

theorem bound_by_lattice_sieve_indicator_bounds {κ : ℕ} (α : is_norm_on_R2 κ m) (j : ℕ) (μ : ℝ) :
    iterative_threshold_construction g i₀ kl uniform_zero_bound m m α.2 j μ ≤ weighted_sum_indicator_sieve_approximation_main_theorems g i₀ kl uniform_zero_bound α j μ := by
  by_cases hμ : ∃ i', μ ∈ g.pairing_map i'
  · obtain ⟨i', hi'⟩ := hμ
    unfold weighted_sum_indicator_sieve_approximation_main_theorems
    rw [sum_concentrates_at_index hi' (fun i hi => by simp [hi])]
    by_cases hb : i' ∈ Finset.Ico (i₀ - kl) (i₀ + uniform_zero_bound)
    · rw [if_pos hb, Set.indicator_of_mem hi', Pi.one_apply, mul_one]
      by_cases hh : i₀ ≤ i'
      · rw [if_pos hh, closed_form_lattice_sieve_indicator_bounds hi' hb hh]
        split_ifs with h1 h2
        · exact zero_le
        · unfold threshold_ratio
          rw [Nat.sub_sub]
        · omega
      · rw [if_neg hh]
        refine (recursive_le_indicator _ _ _ _).trans ?_
        rw [indicator_case_split hi']
        by_cases hj : j < m
        · rw [if_pos hj]
          split_ifs <;> simp
        · rw [if_neg hj, if_neg]
          rintro ⟨-, ⟨h, -⟩ | ⟨-, h⟩⟩ <;> omega
    · rw [if_neg hb]
      refine (recursive_le_indicator _ _ _ _).trans (le_of_eq ?_)
      rw [indicator_case_split hi', if_neg (fun h => hb h.1)]
  · push_neg at hμ
    exact (recursive_le_indicator _ _ _ _).trans (le_of_eq (indicator_zero_outside_support_lattice_sieve_indicator_bounds hμ)) |>.trans (zero_le)

end spectral_character_approximation.pairing_pattern_structure.lattice_sieve_indicator_bounds
