module
public import Proofs.langlands_t_sequence_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.langlands_T_sequence_bounds

open scoped BigOperators

variable {e al real_to_complex : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace langlands_T_sequence_identities

theorem t_zero_formula : min_half_one_minus_al_plus_w al real_to_complex = (1 - max (indicator_nnreal_module_map_teichmuller al real_to_complex) 0) / 2 := by
  unfold min_half_one_minus_al_plus_w indicator_nnreal_module_map_teichmuller
  rcases le_total (2 * al - 1 - 2 * real_to_complex) 0 with hg | hg
  · have h1 : (1 : ℝ) / 2 ≤ 1 - al + real_to_complex := by linarith
    rw [max_eq_right hg, min_eq_left h1]
    norm_num
  · have h1 : 1 - al + real_to_complex ≤ (1 : ℝ) / 2 := by linarith
    rw [max_eq_left hg, min_eq_right h1]
    ring

theorem t_nonneg (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : 0 ≤ T e al real_to_complex ω i := by
  cases i with
  | zero =>
    have h1 := h.monotone_nat_index
    have h2 := h.pos_lattice_elem
    have h3 := h.omega_nonneg 0
    have h4 := h.degree_bound_under_map_over_morphism
    simp only [T, min_half_one_minus_al_plus_w, coefficient_true_branch]
    exact le_min (le_min (by norm_num) (by linarith)) (by linarith)
  | succ i =>
    simp only [T]
    exact le_max_left _ _

theorem t_upper_bound (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : T e al real_to_complex ω i ≤ (1 - max (indicator_nnreal_module_map_teichmuller al real_to_complex) 0) / 2 := by
  rw [← t_zero_formula]
  induction i with
  | zero =>
    simp only [T]
    exact min_le_left _ _
  | succ i ih =>
    simp only [T]
    exact max_le ((t_nonneg h i).trans ih) ((min_le_left _ _).trans ((min_le_left _ _).trans ih))

theorem t_recurrence (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    T e al real_to_complex ω (i + 1) = max 0 (min (T e al real_to_complex ω i) (T e al real_to_complex ω i + ω i + ω (i + 1) - 2 * e)) := by
  have hT := t_upper_bound h i
  have hs := h.h_om_monotone i
  have key : min (T e al real_to_complex ω i) (T e al real_to_complex ω i + ω i + ω (i + 1) - 2 * e) ≤ ω (i + 1) + 1 - coefficient_true_branch e := by
    by_contra hc
    push_neg at hc
    have h1 := hc.trans_le (min_le_left _ _)
    have h2 := hc.trans_le (min_le_right _ _)
    unfold coefficient_true_branch at h1 h2
    linarith
  simp only [T]
  rw [min_right_comm, min_eq_left key]

theorem t_monotone_decreasing (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : T e al real_to_complex ω (i + 1) ≤ T e al real_to_complex ω i := by
  rw [t_recurrence h]
  exact max_le (t_nonneg h i) (min_le_left _ _)

theorem d_between_zero_and_t (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    0 ≤ entropy_bound_function e al real_to_complex ω i ∧ entropy_bound_function e al real_to_complex ω i ≤ T e al real_to_complex ω i := by
  have h0 := t_nonneg h i
  unfold entropy_bound_function
  split_ifs
  · exact ⟨h0, le_rfl⟩
  · exact ⟨le_min h0 h.pos_lattice_elem.le, min_le_left _ _⟩

theorem d_zero_when_t_zero (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) {i : ℕ} (hi : T e al real_to_complex ω i = 0) : entropy_bound_function e al real_to_complex ω i = 0 := by
  have := d_between_zero_and_t h i
  rw [hi] at this
  exact le_antisymm this.2 this.1

theorem q_sequence_nonincreasing (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    q e al real_to_complex ω n i = entropy_bound_function e al real_to_complex ω i + T e al real_to_complex ω (i + 1) + q e al real_to_complex ω n (i + 1) := by
  unfold q
  by_cases opaque_X_property_from_group_data : i + 1 < n
  · have hmem : i + 1 ∈ Finset.Ioo i n := Finset.mem_Ioo.mpr ⟨Nat.lt_succ_self i, opaque_X_property_from_group_data⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have he : (Finset.Ioo i n).erase (i + 1) = Finset.Ioo (i + 1) n := by
      ext l
      simp only [Finset.mem_erase, Finset.mem_Ioo]
      omega
    rw [he]
    ring
  · have hT : T e al real_to_complex ω (i + 1) = 0 := (T_antitone_and_eventually_zero h).2 _ (by omega)
    have h1 : ∑ l ∈ Finset.Ioo i n, (T e al real_to_complex ω l + entropy_bound_function e al real_to_complex ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    have h2 : ∑ l ∈ Finset.Ioo (i + 1) n, (T e al real_to_complex ω l + entropy_bound_function e al real_to_complex ω l) = 0 :=
      Finset.sum_eq_zero fun l hl => by
        rw [Finset.mem_Ioo] at hl
        exfalso
        omega
    rw [h1, h2, hT, d_zero_when_t_zero h hT]
    ring

theorem q_nonneg_langlands_T_sequence_identities (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : 0 ≤ q e al real_to_complex ω n i := by
  unfold q
  exact add_nonneg (d_between_zero_and_t h i).1
    (Finset.sum_nonneg fun l _ => add_nonneg (t_nonneg h l) (d_between_zero_and_t h l).1)

theorem q_zero_when_t_zero (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) {j : ℕ} (hj : T e al real_to_complex ω j = 0) : q e al real_to_complex ω n j = 0 := by
  have hz : ∀ l, j ≤ l → T e al real_to_complex ω l = 0 := fun l hl =>
    le_antisymm ((antitone_nat_of_succ_le (t_monotone_decreasing h) hl).trans hj.le) (t_nonneg h l)
  unfold q
  rw [d_zero_when_t_zero h hj, Finset.sum_eq_zero fun l hl => by
    rw [Finset.mem_Ioo] at hl
    rw [hz l hl.1.le, d_zero_when_t_zero h (hz l hl.1.le), add_zero], add_zero]

theorem eq_integral_step (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    step_mean e al real_to_complex ω n i = q e al real_to_complex ω n (i + 1) + T e al real_to_complex ω (i + 1) +
      (ω i + ω (i + 1) + 1 + T e al real_to_complex ω i - T e al real_to_complex ω (i + 1)) / 2 := by
  unfold step_mean a' c' p delta_i
  rw [q_sequence_nonincreasing h i]
  ring

theorem c_le_a_next_step (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : c' e al real_to_complex ω n i ≤ a' e al real_to_complex ω n (i + 1) := by
  have hT := t_upper_bound h i
  have hT' := t_upper_bound h (i + 1)
  have hs := h.h_om_monotone i
  unfold a' c' p delta_i
  rw [q_sequence_nonincreasing h i]
  linarith

theorem eq_langlands_T_sequence_identities (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : max_of_equivariance_maps e al real_to_complex ω n i = step_mean e al real_to_complex ω n i := by
  have := c_le_a_next_step h i
  have hle : c' e al real_to_complex ω n i ≤ step_mean e al real_to_complex ω n i := by
    unfold step_mean
    linarith
  unfold max_of_equivariance_maps
  exact max_eq_right hle

theorem eq_shift_langlands_T_sequence_identities_2 (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : left_endpoint e al real_to_complex ω n (i + 1) = step_mean e al real_to_complex ω n i := by
  have := c_le_a_next_step h i
  have hle : step_mean e al real_to_complex ω n i ≤ a' e al real_to_complex ω n (i + 1) := by
    unfold step_mean
    linarith
  simp only [left_endpoint]
  exact min_eq_right hle

theorem max_minus_bound_eq (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) :
    max (step_mean e al real_to_complex ω n i - coefficient_true_branch e) 0 = combined_right_adjustment e al real_to_complex ω n i := by
  have hsucc := t_recurrence h i
  have h0 := t_nonneg h i
  have integral_valued_implies_bounded_denominator := q_nonneg_langlands_T_sequence_identities h (i + 1)
  rw [eq_integral_step h i]
  unfold combined_right_adjustment right_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.error_bound_no_gamma coefficient_true_branch
  rw [q_sequence_nonincreasing h i]
  rcases le_or_gt 0 (ω i + ω (i + 1) - 2 * e) with hs | hs
  · have hT : T e al real_to_complex ω (i + 1) = T e al real_to_complex ω i := by
      rw [hsucc, min_eq_left (by linarith : T e al real_to_complex ω i ≤ T e al real_to_complex ω i + ω i + ω (i + 1) - 2 * e),
        max_eq_right h0]
    rw [hT]
    refine (max_eq_left ?_).trans ?_
    · linarith
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ (ω i + ω (i + 1)) / 2 - e)]
      ring
  · have hb : max ((ω i + ω (i + 1)) / 2 - e) 0 = 0 := max_eq_right (by linarith)
    rw [hb]
    rcases le_or_gt 0 (T e al real_to_complex ω i + ω i + ω (i + 1) - 2 * e) with ht | ht
    · have hT : T e al real_to_complex ω (i + 1) = T e al real_to_complex ω i + ω i + ω (i + 1) - 2 * e := by
        rw [hsucc, min_eq_right (by linarith : T e al real_to_complex ω i + ω i + ω (i + 1) - 2 * e ≤ T e al real_to_complex ω i),
          max_eq_right ht]
      rw [hT]
      refine (max_eq_left ?_).trans ?_
      · linarith
      · ring
    · have hT : T e al real_to_complex ω (i + 1) = 0 := by
        rw [hsucc, min_eq_right (by linarith : T e al real_to_complex ω i + ω i + ω (i + 1) - 2 * e ≤ T e al real_to_complex ω i),
          max_eq_left ht.le]
      rw [hT, q_zero_when_t_zero h hT]
      refine (max_eq_right ?_).trans ?_
      · linarith
      · ring

theorem eq_shift_langlands_T_sequence_identities_3 (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : combined_left_adjustment e al real_to_complex ω n (i + 1) = combined_right_adjustment e al real_to_complex ω n i := by
  unfold combined_left_adjustment combined_right_adjustment p delta_i left_gap_positive_part_langlands_T_sequence_bounds right_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.scaled_error_bound_gamma iterate_step_gap_bounds.error_bound_no_gamma iterate_step_gap_bounds.fin_pred
  rw [if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, q_sequence_nonincreasing h i]
  ring

theorem lower_bound_half (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : 1 / 2 ≤ step_mean e al real_to_complex ω n i := by
  rw [eq_integral_step h i]
  have := q_nonneg_langlands_T_sequence_identities h (i + 1)
  have := t_nonneg h (i + 1)
  have := t_monotone_decreasing h i
  have := h.omega_nonneg i
  have := h.omega_nonneg (i + 1)
  linarith

theorem monotone_decreasing_langlands_T_sequence_identities (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) : step_mean e al real_to_complex ω n (i + 1) ≤ step_mean e al real_to_complex ω n i := by
  rw [eq_integral_step h i, eq_integral_step h (i + 1), q_sequence_nonincreasing h (i + 1)]
  have := (d_between_zero_and_t h (i + 1)).1
  have := t_nonneg h i
  have := t_nonneg h (i + 1 + 1)
  have := h.alternating_bilinear_form_antisymmetry (show i ≤ i + 1 + 1 by omega)
  linarith

theorem zero_le_a_prime_zero (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) : step_mean e al real_to_complex ω n 0 ≤ a' e al real_to_complex ω n 0 := by
  have := (d_between_zero_and_t h 0).1
  have := t_nonneg h (0 + 1)
  have := t_upper_bound h 0
  have := le_max_right (indicator_nnreal_module_map_teichmuller al real_to_complex) 0
  have := h.alternating_bilinear_form_antisymmetry (Nat.zero_le (0 + 1))
  unfold step_mean a' c' p delta_i
  rw [q_sequence_nonincreasing h 0]
  linarith

end langlands_T_sequence_identities

end additive_combinatorics_sieve.langlands_T_sequence_bounds
