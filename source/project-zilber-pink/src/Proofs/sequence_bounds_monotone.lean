module
public import Proofs.langlands_t_sequence_bounds
import Proofs.langlands_t_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.langlands_T_sequence_bounds

open scoped BigOperators

variable {e al real_to_complex : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem sequence_bounds_and_monotonicity (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) (hi : i < n) :
    1 / 2 ≤ left_endpoint e al real_to_complex ω n i ∧ 1 / 2 ≤ max_of_equivariance_maps e al real_to_complex ω n i ∧ max_of_equivariance_maps e al real_to_complex ω n i ≤ left_endpoint e al real_to_complex ω n i ∧
      left_endpoint e al real_to_complex ω n (i + 1) ≤ max_of_equivariance_maps e al real_to_complex ω n i := by
  have hY : max_of_equivariance_maps e al real_to_complex ω n i = step_mean e al real_to_complex ω n i := langlands_T_sequence_identities.eq_langlands_T_sequence_identities h i
  have hXY : max_of_equivariance_maps e al real_to_complex ω n i ≤ left_endpoint e al real_to_complex ω n i := by
    rw [hY]
    cases i with
    | zero =>
      simp only [left_endpoint]
      exact langlands_T_sequence_identities.zero_le_a_prime_zero h
    | succ j =>
      rw [langlands_T_sequence_identities.eq_shift_langlands_T_sequence_identities_2 h j]
      exact langlands_T_sequence_identities.monotone_decreasing_langlands_T_sequence_identities h j
  have hm := langlands_T_sequence_identities.lower_bound_half h i
  refine ⟨by linarith, by rw [hY]; exact hm, hXY, (langlands_T_sequence_identities.eq_shift_langlands_T_sequence_identities_2 h i).le.trans hY.ge⟩

theorem sequence_terminal_value (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) : left_endpoint e al real_to_complex ω n n = 1 / 2 := by
  have hn := h.h_threshold_2
  have he := h.chain_edge_lengths_positive
  have hn3 : i₀ + 3 ≤ n := by
    have : (0 : ℝ) < 1 / (2 * e) := by positivity
    exact_mod_cast (show ((i₀ + 3 : ℕ) : ℝ) ≤ n by push_cast; linarith)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hTm : T e al real_to_complex ω m = 0 := (T_antitone_and_eventually_zero h).2 m (by omega)
  have lattice_elem_zero : T e al real_to_complex ω (m + 1) = 0 := (T_antitone_and_eventually_zero h).2 (m + 1) (by omega)
  rw [langlands_T_sequence_identities.eq_shift_langlands_T_sequence_identities_2 h m, langlands_T_sequence_identities.eq_integral_step h m, hTm, lattice_elem_zero, langlands_T_sequence_identities.q_zero_when_t_zero h lattice_elem_zero, h.commuting_element_orthogonality m (by omega),
    h.commuting_element_orthogonality (m + 1) (by omega)]
  norm_num

theorem max_difference_identification (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) (hi : i < n) :
    max (left_endpoint e al real_to_complex ω n i - coefficient_true_branch e) 0 = combined_left_adjustment e al real_to_complex ω n i ∧ max (max_of_equivariance_maps e al real_to_complex ω n i - coefficient_true_branch e) 0 = combined_right_adjustment e al real_to_complex ω n i := by
  refine ⟨?_, by rw [langlands_T_sequence_identities.eq_langlands_T_sequence_identities h i]; exact langlands_T_sequence_identities.max_minus_bound_eq h i⟩
  cases i with
  | zero =>
    simp only [left_endpoint]
    exact langlands_T_sequence_identities.max_expression_equals_target h
  | succ j => rw [langlands_T_sequence_identities.eq_shift_langlands_T_sequence_identities_2 h j, langlands_T_sequence_identities.max_minus_bound_eq h j, langlands_T_sequence_identities.eq_shift_langlands_T_sequence_identities_3 h j]

theorem d_in_unit_interval (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) (hi : i < n) : 0 ≤ d e al real_to_complex ω n i ∧ d e al real_to_complex ω n i ≤ 1 := by
  rw [langlands_T_sequence_identities.decomposition_of_d]
  have hk := langlands_T_sequence_identities.d_between_zero_and_t h i
  have hT := langlands_T_sequence_identities.t_upper_bound h i
  have hb := (sandwiches h i).1
  have hs := (difference_bounded_by_max_expression h i).1
  unfold delta_i
  constructor <;> linarith

theorem truncated_expression_identity (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) (hi : i < n) {r : ℝ} (hr : 0 ≤ r) (hra : min 1 r = al) :
    max (2 * min (d e al real_to_complex ω n i) r - d e al real_to_complex ω n i - 2 * real_to_complex) 0 =
      delta_i e al real_to_complex ω i + left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i - right_gap_positive_part_langlands_T_sequence_bounds e ω i := by
  have hd := d_in_unit_interval h i hi
  have exists_orthogonal_nilpotent_element : min (d e al real_to_complex ω n i) r = min (d e al real_to_complex ω n i) al := by
    rcases le_total r 1 with h1 | h1
    · congr 1
      rw [← hra, min_eq_right h1]
    · have implies_hecke_eigenvec_and_sl2_triple_3 : al = 1 := by rw [← hra, min_eq_left h1]
      rw [min_eq_left (hd.2.trans  h1)]
      exact (min_eq_left (hd.2.trans implies_hecke_eigenvec_and_sl2_triple_3.ge)).symm
  rw [exists_orthogonal_nilpotent_element, (langlands_T_sequence_identities.max_identity_for_bounded_d h i hd.2).1]
  ring

theorem positivity_implies_equality_and_bound (h : lie_submodule_congruence_data e al real_to_complex ω n i₀) (i : ℕ) (hi : i < n) (ht : 0 < delta_i e al real_to_complex ω i) :
    entropy_bound_function e al real_to_complex ω i = real_to_complex ∧ d e al real_to_complex ω n i ≤ al :=
  (langlands_T_sequence_identities.max_identity_for_bounded_d h i (d_in_unit_interval h i hi).2).2 ht

end additive_combinatorics_sieve.langlands_T_sequence_bounds
