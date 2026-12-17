module
public import Proofs.langlands_sequence_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.langlands_T_sequence_bounds

open scoped BigOperators

variable {e al real_to_complex : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem max_zero_sq_eq_max_mul_self (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]; ring
  · rw [max_eq_left hu]; ring

theorem max_zero_sub_le_max_sub_zero (a b : ℝ) : max a 0 - max b 0 ≤ max (a - b) 0 := by
  have h1 : a ≤ max (a - b) 0 + max b 0 := by linarith [le_max_left (a - b) 0, le_max_left b 0]
  have h2 : (0 : ℝ) ≤ max (a - b) 0 + max b 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith [max_le h1 h2]

theorem index_lower_bound_langlands_T_sequence_bounds (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) : i₀ + 3 ≤ n := by
  have he := h.chain_edge_lengths_positive
  have hp : (0 : ℝ) < 1 / (2 * e) := by positivity
  have : (i₀ : ℝ) + 3 ≤ n := by linarith [h.h_threshold_2]
  exact_mod_cast this

theorem T_base_case : T e al real_to_complex ω 0 = min (min_half_one_minus_al_plus_w al real_to_complex) (ω 0 + 1 - coefficient_true_branch e) := rfl

theorem t_recurrence (i : ℕ) : T e al real_to_complex ω (i + 1) =
    max 0 (min (min (T e al real_to_complex ω i) (ω (i + 1) + 1 - coefficient_true_branch e)) (T e al real_to_complex ω i + ω i + ω (i + 1) - 2 * e)) := rfl

theorem min_half_one_minus_al_plus_w_le_half : min_half_one_minus_al_plus_w al real_to_complex ≤ 1 / 2 := min_le_left _ _

theorem t_nonneg (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : 0 ≤ T e al real_to_complex ω i := by
  cases i with
  | zero =>
    rw [T_base_case]
    refine le_min ?_ ?_
    · unfold min_half_one_minus_al_plus_w; exact le_min (by norm_num) (by linarith [h.monotone_nat_index, h.pos_lattice_elem])
    · unfold coefficient_true_branch; linarith [h.omega_nonneg 0, h.degree_bound_under_map_over_morphism]
  | succ i => rw [t_recurrence]; exact le_max_left _ _

theorem t_monotone_decreasing (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : T e al real_to_complex ω (i + 1) ≤ T e al real_to_complex ω i := by
  rw [t_recurrence]; exact max_le (t_nonneg h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem T_bounded_by (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : T e al real_to_complex ω i ≤ min_half_one_minus_al_plus_w al real_to_complex := by
  induction i with
  | zero => rw [T_base_case]; exact min_le_left _ _
  | succ i ih => exact (t_monotone_decreasing h i).trans ih

theorem T_decay_bound (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (k : ℕ) :
    T e al real_to_complex ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (T_bounded_by h _).trans (min_half_one_minus_al_plus_w_le_half.trans (le_max_right _ _))
  | succ k ih =>
    have coordinate_satisfies_H : ω (i₀ + k + 1) = 0 := h.commuting_element_orthogonality _ (by omega)
    have norm_nonneg_z : ω (i₀ + k) = 0 := h.commuting_element_orthogonality _ (by omega)
    have h1 : T e al real_to_complex ω (i₀ + k + 1) ≤ max 0 (T e al real_to_complex ω (i₀ + k) - 2 * e) := by
      rw [t_recurrence, coordinate_satisfies_H, norm_nonneg_z]
      exact max_le_max le_rfl ((min_le_right _ _).trans (by linarith))
    show T e al real_to_complex ω (i₀ + k + 1) ≤ _
    push_cast
    refine h1.trans (max_le (le_max_left _ _) ?_)
    rcases le_total (1 / 2 - 2 * e * k) 0 with hk | hk
    · rw [max_eq_left hk] at ih
      linarith [h.chain_edge_lengths_positive, le_max_left (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]
    · rw [max_eq_right hk] at ih
      linarith [le_max_right (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]

theorem T_eventually_zero (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) (hi : n - 1 ≤ i) : T e al real_to_complex ω i = 0 := by
  have he := h.chain_edge_lengths_positive
  have hn3 := index_lower_bound_langlands_T_sequence_bounds h
  obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
  have hk : (n : ℝ) ≤ i₀ + k + 1 := by exact_mod_cast (show n ≤ i₀ + k + 1 by omega)
  have hk' : 1 / (2 * e) + 2 ≤ (k : ℝ) := by linarith [h.h_threshold_2]
  have h2 : 2 * e * (1 / (2 * e) + 2) ≤ 2 * e * k := mul_le_mul_of_nonneg_left hk' (by linarith)
  have h1 : 2 * e * (1 / (2 * e) + 2) = 1 + 4 * e := by
    rw [mul_add, mul_one_div_cancel (by linarith : (2 : ℝ) * e ≠ 0)]; ring
  have hT := T_decay_bound h k
  rw [max_eq_left (by linarith)] at hT
  exact le_antisymm hT (t_nonneg h _)

theorem entropy_bound_nonneg (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : 0 ≤ entropy_bound_function e al real_to_complex ω i := by
  unfold entropy_bound_function
  split_ifs
  · exact t_nonneg h i
  · exact le_min (t_nonneg h i) h.pos_lattice_elem.le

theorem le_T_langlands_T_sequence_bounds (i : ℕ) : entropy_bound_function e al real_to_complex ω i ≤ T e al real_to_complex ω i := by
  unfold entropy_bound_function
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem q_decomposition_langlands_T_sequence_bounds (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    q e al real_to_complex ω n i = entropy_bound_function e al real_to_complex ω i + T e al real_to_complex ω (i + 1) + q e al real_to_complex ω n (i + 1) := by
  unfold q
  by_cases hi : i + 1 < n
  · have hs : Finset.Ioo i n = insert (i + 1) (Finset.Ioo (i + 1) n) := by
      ext l; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]; ring
  · have h1 : Finset.Ioo i n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have h2 : Finset.Ioo (i + 1) n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have hT : T e al real_to_complex ω (i + 1) = 0 := T_eventually_zero h _ (by omega)
    have from_membership : entropy_bound_function e al real_to_complex ω (i + 1) ≤ T e al real_to_complex ω (i + 1) := le_T_langlands_T_sequence_bounds _
    have hk : entropy_bound_function e al real_to_complex ω (i + 1) = 0 := le_antisymm (by linarith) (entropy_bound_nonneg h _)
    rw [h1, h2, Finset.sum_empty, hT, hk]; ring

theorem omega_approximation_bounds (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    ω (i + 1) ≤ iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω i ∧ ω i ≤ iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω i ∧
      iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω i - ω i ≤ max (indicator_nnreal_module_map_teichmuller al real_to_complex) 0 := by
  unfold iterate_step_gap_bounds.fin_pred
  split_ifs with hi
  · subst hi
    have height_zero_one_bound_2 := h.alternating_bilinear_form_antisymmetry (Nat.zero_le (0 + 1))
    have hm := le_max_right (indicator_nnreal_module_map_teichmuller al real_to_complex) 0
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨h.alternating_bilinear_form_antisymmetry (by omega), h.alternating_bilinear_form_antisymmetry (by omega), ?_⟩
    have hs := h.h_om_monotone (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith

theorem succ_eq_langlands_T_sequence_bounds (i : ℕ) : left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω (i + 1) = right_gap_positive_part_langlands_T_sequence_bounds e ω i := by
  simp [left_gap_positive_part_langlands_T_sequence_bounds, right_gap_positive_part_langlands_T_sequence_bounds, iterate_step_gap_bounds.scaled_error_bound_gamma, iterate_step_gap_bounds.error_bound_no_gamma, iterate_step_gap_bounds.fin_pred]

theorem omega_vanishes_under_negative_condition (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (hg : indicator_nnreal_module_map_teichmuller al real_to_complex < 0) (i : ℕ) : ω i = 0 := by
  have reduce_polynomial_identity_to_S : ∀ j, ω j ≤ ω (j + 1) := fun j => by
    have := h.h_om_monotone j
    rw [max_eq_right hg.le] at this
    linarith
  have hk : ∀ k, ω i ≤ ω (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (reduce_polynomial_identity_to_S (i + k))
  have h1 := hk i₀
  rw [h.commuting_element_orthogonality (i + i₀) (by omega)] at h1
  linarith [h.omega_nonneg i]

theorem T_antitone_and_eventually_zero (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) :
    Antitone (T e al real_to_complex ω) ∧ ∀ i, n - 1 ≤ i → T e al real_to_complex ω i = 0 :=
  ⟨antitone_nat_of_succ_le (t_monotone_decreasing h), fun i hi => T_eventually_zero h i hi⟩

theorem le_inv_T_pow4 (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : delta_i e al real_to_complex ω i ≤ 1 - al := by
  have hT := T_bounded_by h i
  have hs : min_half_one_minus_al_plus_w al real_to_complex ≤ 1 - al + real_to_complex := min_le_right _ _
  have implies_hecke_eigenvec_and_sl2_triple_3 := h.monotone_nat_index
  unfold delta_i entropy_bound_function
  split_ifs with hc
  · linarith
  · rcases le_total (T e al real_to_complex ω i) real_to_complex with ht | ht
    · rw [min_eq_left ht]; linarith
    · rw [min_eq_right ht]; linarith

theorem sandwiches (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    right_gap_positive_part_langlands_T_sequence_bounds e ω i ≤ left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i ∧ left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω (i + 1) ≤ right_gap_positive_part_langlands_T_sequence_bounds e ω i := by
  refine ⟨?_, (succ_eq_langlands_T_sequence_bounds i).le⟩
  have h1 := (omega_approximation_bounds h i).1
  unfold left_gap_positive_part_langlands_T_sequence_bounds right_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.scaled_error_bound_gamma iterate_step_gap_bounds.error_bound_no_gamma
  exact max_le_max (by linarith) le_rfl

theorem difference_bounded_by_max_expression (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i - right_gap_positive_part_langlands_T_sequence_bounds e ω i ≤ max (indicator_nnreal_module_map_teichmuller al real_to_complex) 0 ∧ max (indicator_nnreal_module_map_teichmuller al real_to_complex) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold indicator_nnreal_module_map_teichmuller; linarith [h.monotone_nat_index, h.pos_lattice_elem]) zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := omega_approximation_bounds h i
  have hs := h.h_om_monotone i
  have hm := le_max_right (indicator_nnreal_module_map_teichmuller al real_to_complex) 0
  unfold left_gap_positive_part_langlands_T_sequence_bounds right_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.scaled_error_bound_gamma iterate_step_gap_bounds.error_bound_no_gamma
  refine (max_zero_sub_le_max_sub_zero _ _).trans (max_le ?_ hm)
  linarith

theorem q_p_chain_of_inequalities (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    0 ≤ q e al real_to_complex ω n i ∧ q e al real_to_complex ω n i ≤ p e al real_to_complex ω n i ∧ p e al real_to_complex ω n i ≤ n ∧
      p e al real_to_complex ω n (i + 1) ≤ q e al real_to_complex ω n i := by
  have h_comp_cond : ∀ l, 0 ≤ entropy_bound_function e al real_to_complex ω l := entropy_bound_nonneg h
  have h_length_bound_4 : ∀ l, entropy_bound_function e al real_to_complex ω l ≤ T e al real_to_complex ω l := fun l => le_T_langlands_T_sequence_bounds l
  have h_measure_bound_3 : ∀ l, 0 ≤ delta_i e al real_to_complex ω l := fun l => by unfold delta_i; linarith [h_length_bound_4 l]
  have htT : ∀ l, delta_i e al real_to_complex ω l ≤ T e al real_to_complex ω l := fun l => by unfold delta_i; linarith [h_comp_cond l]
  have hq : ∀ l, 0 ≤ q e al real_to_complex ω n l := fun l =>
    add_nonneg (h_comp_cond l) (Finset.sum_nonneg fun m _ => add_nonneg (t_nonneg h m) (h_comp_cond m))
  have half_r_s_eq : ∀ l, T e al real_to_complex ω l ≤ 1 / 2 := fun l => (T_bounded_by h l).trans min_half_one_minus_al_plus_w_le_half
  refine ⟨hq i, ?_, ?_, ?_⟩
  · unfold p; linarith [h_measure_bound_3 i]
  · have hsum : ∑ l ∈ Finset.Ioo i n, (T e al real_to_complex ω l + entropy_bound_function e al real_to_complex ω l) ≤ ((Finset.Ioo i n).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l => T e al real_to_complex ω l + entropy_bound_function e al real_to_complex ω l) 1
        (fun l _ => by linarith [half_r_s_eq l, h_length_bound_4 l])
      simpa using this
    have hn3 := index_lower_bound_langlands_T_sequence_bounds h
    have hcard : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by
      have : (Finset.Ioo i n).card + 1 ≤ n := by rw [Nat.card_Ioo]; omega
      exact_mod_cast this
    have hp : p e al real_to_complex ω n i = T e al real_to_complex ω i + ∑ l ∈ Finset.Ioo i n, (T e al real_to_complex ω l + entropy_bound_function e al real_to_complex ω l) := by
      unfold p q delta_i; ring
    rw [hp]; linarith [half_r_s_eq i]
  · show q e al real_to_complex ω n (i + 1) + delta_i e al real_to_complex ω (i + 1) ≤ q e al real_to_complex ω n i
    rw [q_decomposition_langlands_T_sequence_bounds h i]; linarith [htT (i + 1), h_comp_cond i]

theorem sum_identity_squares (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * coefficient_true_branch e) * right_gap_positive_part_langlands_T_sequence_bounds e ω i +
        (ω i + al - real_to_complex - coefficient_true_branch e) * (left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i - right_gap_positive_part_langlands_T_sequence_bounds e ω i)) =
      ∑ i ∈ Finset.range n, (left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i ^ 2 + right_gap_positive_part_langlands_T_sequence_bounds e ω i ^ 2) := by
  have log_height_bound_2 : ∀ i, ((2 * ω i + 1 - 2 * coefficient_true_branch e) * right_gap_positive_part_langlands_T_sequence_bounds e ω i +
      (ω i + al - real_to_complex - coefficient_true_branch e) * (left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i - right_gap_positive_part_langlands_T_sequence_bounds e ω i)) - (left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i ^ 2 + right_gap_positive_part_langlands_T_sequence_bounds e ω i ^ 2) =
      left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω (i + 1) * ((iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω (i + 1) - ω (i + 1)) / 2 - indicator_nnreal_module_map_teichmuller al real_to_complex / 2) -
      left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i * ((iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω i - ω i) / 2 - indicator_nnreal_module_map_teichmuller al real_to_complex / 2) := by
    intro i
    have hp : iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω (i + 1) = ω i := by simp [iterate_step_gap_bounds.fin_pred]
    have hx2 : left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i ^ 2 = left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i * ((iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω i + ω i) / 2 - e) := max_zero_sq_eq_max_mul_self _
    have hy2 : right_gap_positive_part_langlands_T_sequence_bounds e ω i ^ 2 = right_gap_positive_part_langlands_T_sequence_bounds e ω i * ((ω i + ω (i + 1)) / 2 - e) := max_zero_sq_eq_max_mul_self _
    rw [hp, hx2, hy2, succ_eq_langlands_T_sequence_bounds]
    unfold coefficient_true_branch indicator_nnreal_module_map_teichmuller; ring
  have hF0 : left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω 0 * ((iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω 0 - ω 0) / 2 - indicator_nnreal_module_map_teichmuller al real_to_complex / 2) = 0 := by
    rcases le_or_gt 0 (indicator_nnreal_module_map_teichmuller al real_to_complex) with hg | hg
    · have hp0 : iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω 0 = ω 0 + indicator_nnreal_module_map_teichmuller al real_to_complex := by simp [iterate_step_gap_bounds.fin_pred, max_eq_left hg]
      rw [hp0]; ring
    · have hb : left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω 0 = 0 := by
        have hz := omega_vanishes_under_negative_condition h hg
        unfold left_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.scaled_error_bound_gamma iterate_step_gap_bounds.fin_pred
        rw [hz 0, max_eq_right hg.le]
        simp only [↓reduceIte]
        exact max_eq_right (by linarith [h.chain_edge_lengths_positive])
      rw [hb, zero_mul]
  have hFn : left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω n * ((iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω n - ω n) / 2 - indicator_nnreal_module_map_teichmuller al real_to_complex / 2) = 0 := by
    have hn := index_lower_bound_langlands_T_sequence_bounds h
    have hb : left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω n = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [succ_eq_langlands_T_sequence_bounds]
      unfold right_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.error_bound_no_gamma
      rw [h.commuting_element_orthogonality m (by omega), h.commuting_element_orthogonality (m + 1) (by omega)]
      exact max_eq_right (by linarith [h.chain_edge_lengths_positive])
    rw [hb, zero_mul]
  have key : ∑ i ∈ Finset.range n, (((2 * ω i + 1 - 2 * coefficient_true_branch e) * right_gap_positive_part_langlands_T_sequence_bounds e ω i +
      (ω i + al - real_to_complex - coefficient_true_branch e) * (left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i - right_gap_positive_part_langlands_T_sequence_bounds e ω i)) - (left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i ^ 2 + right_gap_positive_part_langlands_T_sequence_bounds e ω i ^ 2)) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => log_height_bound_2 i),
      Finset.sum_range_sub (fun i => left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i * ((iterate_step_gap_bounds.fin_pred (indicator_nnreal_module_map_teichmuller al real_to_complex) ω i - ω i) / 2 - indicator_nnreal_module_map_teichmuller al real_to_complex / 2)) n]
    rw [hFn, hF0, sub_zero]
  rw [Finset.sum_sub_distrib] at key
  linarith

end additive_combinatorics_sieve.langlands_T_sequence_bounds
