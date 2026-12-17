module
public import Proofs.sequence_bounds_monotone
public import Proofs.matrix_sieve_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.error_bound_vanishing_sequences
open additive_combinatorics_sieve.langlands_T_sequence_bounds

variable {e S : ℝ} {n i₀ : ℕ}

section Point

variable {x y : ℝ} {w : ℕ → ℝ}

theorem index_bound_from_hypothesis (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) : i₀ + 3 ≤ n := by
  have h1 := H.h_threshold_2
  have h2 : 0 < 1 / (2 * e) := by have := H.chain_edge_lengths_positive; positivity
  have h3 : (i₀ : ℝ) + 3 ≤ n := by linarith
  exact_mod_cast h3

theorem T_base_case (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : n ≤ i) : langlands_T_sequence_bounds.T e x y w i = 0 :=
  (langlands_T_sequence_bounds.T_antitone_and_eventually_zero H).2 i (by omega)

theorem vanishes_beyond_n_error_bound_vanishing_sequences_2 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : n ≤ i) : langlands_T_sequence_bounds.entropy_bound_function e x y w i = 0 := by
  unfold langlands_T_sequence_bounds.entropy_bound_function
  rw [T_base_case H hi]
  split_ifs
  · rfl
  · exact min_eq_left H.pos_lattice_elem.le

theorem q_vanishes_beyond_n (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : n ≤ i) : langlands_T_sequence_bounds.q e x y w n i = 0 := by
  unfold langlands_T_sequence_bounds.q
  rw [vanishes_beyond_n_error_bound_vanishing_sequences_2 H hi, Finset.Ioo_eq_empty (show ¬ i < n by omega), Finset.sum_empty, add_zero]

theorem p_vanishes_beyond_n (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : n ≤ i) : langlands_T_sequence_bounds.p e x y w n i = 0 := by
  unfold langlands_T_sequence_bounds.p langlands_T_sequence_bounds.delta_i
  rw [q_vanishes_beyond_n H hi, vanishes_beyond_n_error_bound_vanishing_sequences_2 H hi, T_base_case H hi]
  norm_num

theorem vanishes_beyond_n_error_bound_vanishing_sequences_3 (γ : ℝ) (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : iterate_step_gap_bounds.scaled_error_bound_gamma γ e w i = 0 := by
  unfold iterate_step_gap_bounds.scaled_error_bound_gamma iterate_step_gap_bounds.fin_pred
  rw [if_neg (show ¬ i = 0 by omega), hz (i - 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem vanishes_beyond_n_error_bound_vanishing_sequences_4 (he : 0 < e) (hz : ∀ i, i₀ ≤ i → w i = 0) (hn : i₀ + 3 ≤ n) {i : ℕ}
    (hi : n ≤ i) : iterate_step_gap_bounds.error_bound_no_gamma e w i = 0 := by
  unfold iterate_step_gap_bounds.error_bound_no_gamma
  rw [hz (i + 1) (by omega), hz i (by omega)]
  exact max_eq_right (by linarith)

theorem antitone_error_bound_vanishing_sequences_2 (γ : ℝ) (hw : Antitone w) (i : ℕ) :
    iterate_step_gap_bounds.scaled_error_bound_gamma γ e w (i + 1) ≤ iterate_step_gap_bounds.scaled_error_bound_gamma γ e w i := by
  have h1 : iterate_step_gap_bounds.fin_pred γ w (i + 1) = w i := by
    unfold iterate_step_gap_bounds.fin_pred
    rw [if_neg (Nat.succ_ne_zero i), Nat.add_sub_cancel]
  have h2 : w (i + 1) ≤ iterate_step_gap_bounds.fin_pred γ w i := by
    unfold iterate_step_gap_bounds.fin_pred
    split_ifs with h
    · subst h
      have := hw (Nat.zero_le (0 + 1))
      linarith [le_max_right γ 0]
    · exact hw (by omega)
  unfold iterate_step_gap_bounds.scaled_error_bound_gamma
  exact max_le_max (by linarith) le_rfl

theorem antitone_error_bound_vanishing_sequences_3 (hw : Antitone w) (i : ℕ) : iterate_step_gap_bounds.error_bound_no_gamma e w (i + 1) ≤ iterate_step_gap_bounds.error_bound_no_gamma e w i := by
  unfold iterate_step_gap_bounds.error_bound_no_gamma
  exact max_le_max (by linarith [hw (Nat.le_succ i), hw (Nat.le_succ (i + 1))]) le_rfl

theorem gamma_e_bound_le_C_plus_one (γ : ℝ) (hγ : γ ≤ 1) (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    iterate_step_gap_bounds.scaled_error_bound_gamma γ e w i ≤ S + 1 := by
  have h1 : iterate_step_gap_bounds.fin_pred γ w i ≤ S + 1 := by
    unfold iterate_step_gap_bounds.fin_pred
    split_ifs
    · linarith [hS 0, max_le hγ zero_le_one]
    · linarith [hS (i - 1)]
  unfold iterate_step_gap_bounds.scaled_error_bound_gamma
  exact max_le (by linarith [hS i]) (by linarith [hS 0])

theorem e_bound_le_C_plus_one (he : 0 < e) (hS : ∀ i, w i ≤ S) (hw0 : 0 ≤ w 0) (i : ℕ) :
    iterate_step_gap_bounds.error_bound_no_gamma e w i ≤ S + 1 := by
  unfold iterate_step_gap_bounds.error_bound_no_gamma
  exact max_le (by linarith [hS i, hS (i + 1)]) (by linarith [hS 0])

theorem vanishes_beyond_n_error_bound_vanishing_sequences_5 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : n ≤ i) : langlands_T_sequence_bounds.left_gap_positive_part_langlands_T_sequence_bounds e x y w i = 0 :=
  vanishes_beyond_n_error_bound_vanishing_sequences_3 _ H.chain_edge_lengths_positive H.commuting_element_orthogonality (index_bound_from_hypothesis H) hi

theorem vanishes_beyond_n_error_bound_vanishing_sequences_6 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : n ≤ i) : langlands_T_sequence_bounds.right_gap_positive_part_langlands_T_sequence_bounds e w i = 0 :=
  vanishes_beyond_n_error_bound_vanishing_sequences_4 H.chain_edge_lengths_positive H.commuting_element_orthogonality (index_bound_from_hypothesis H) hi

theorem vanishes_beyond_n_error_bound_vanishing_sequences_7 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : n ≤ i) : langlands_T_sequence_bounds.combined_left_adjustment e x y w n i = 0 := by
  unfold langlands_T_sequence_bounds.combined_left_adjustment
  rw [p_vanishes_beyond_n H hi, vanishes_beyond_n_error_bound_vanishing_sequences_5 H hi, vanishes_beyond_n_error_bound_vanishing_sequences_2 H hi]
  norm_num

theorem vanishes_beyond_n_error_bound_vanishing_sequences_8 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : n ≤ i) : langlands_T_sequence_bounds.combined_right_adjustment e x y w n i = 0 := by
  unfold langlands_T_sequence_bounds.combined_right_adjustment
  rw [q_vanishes_beyond_n H hi, vanishes_beyond_n_error_bound_vanishing_sequences_6 H hi, vanishes_beyond_n_error_bound_vanishing_sequences_2 H hi]
  norm_num

theorem p_sequence_nonincreasing (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (i : ℕ) :
    langlands_T_sequence_bounds.p e x y w n (i + 1) ≤ langlands_T_sequence_bounds.p e x y w n i :=
  (langlands_T_sequence_bounds.q_p_chain_of_inequalities H i).2.2.2.trans (langlands_T_sequence_bounds.q_p_chain_of_inequalities H i).2.1

theorem q_sequence_nonincreasing (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (i : ℕ) :
    langlands_T_sequence_bounds.q e x y w n (i + 1) ≤ langlands_T_sequence_bounds.q e x y w n i :=
  (langlands_T_sequence_bounds.q_p_chain_of_inequalities H (i + 1)).2.1.trans (langlands_T_sequence_bounds.q_p_chain_of_inequalities H i).2.2.2

theorem eq_shift_langlands_T_sequence_identities_2 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    langlands_T_sequence_bounds.left_endpoint e x y w n (i + 1) ≤ langlands_T_sequence_bounds.left_endpoint e x y w n i :=
  (langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H i (by omega)).2.2.2.trans (langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H i (by omega)).2.2.1

theorem nonincreasing_error_bound_vanishing_sequences_3 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) {i : ℕ} (hi : i + 1 < n) :
    langlands_T_sequence_bounds.max_of_equivariance_maps e x y w n (i + 1) ≤ langlands_T_sequence_bounds.max_of_equivariance_maps e x y w n i :=
  (langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H (i + 1) hi).2.2.1.trans (langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H i (by omega)).2.2.2

theorem a_prime_upper_bound (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    langlands_T_sequence_bounds.a' e x y w n i ≤ S + 1 + n := by
  have h := langlands_T_sequence_bounds.q_p_chain_of_inequalities H i
  unfold langlands_T_sequence_bounds.a'
  linarith [hS i]

theorem le_a_prime (i : ℕ) : langlands_T_sequence_bounds.left_endpoint e x y w n i ≤ langlands_T_sequence_bounds.a' e x y w n i := by
  cases i with
  | zero => exact le_rfl
  | succ i => exact min_le_left _ _

theorem n_le_S_plus_one_plus_n (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) : (n : ℝ) ≤ S + 1 + n := by
  linarith [H.omega_nonneg 0, hS 0]

theorem S_plus_one_plus_n_nonneg (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) : 0 ≤ S + 1 + n := by
  linarith [H.omega_nonneg 0, hS 0, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem upper_bound_error_bound_vanishing_sequences_2 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    langlands_T_sequence_bounds.left_endpoint e x y w n i ≤ S + 1 + n :=
  (le_a_prime i).trans (a_prime_upper_bound H hS i)

theorem eq_shift_langlands_T_sequence_identities_3 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (i : ℕ) :
    langlands_T_sequence_bounds.combined_left_adjustment e x y w n (i + 1) ≤ max (langlands_T_sequence_bounds.combined_left_adjustment e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (langlands_T_sequence_bounds.max_difference_identification H (i + 1) hi).1, ← (langlands_T_sequence_bounds.max_difference_identification H i (by omega)).1]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (eq_shift_langlands_T_sequence_identities_2 H hi) _) le_rfl)
  · rw [vanishes_beyond_n_error_bound_vanishing_sequences_7 H hi]
    exact le_max_right _ _

theorem step_bound_error_bound_vanishing_sequences_3 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (i : ℕ) :
    langlands_T_sequence_bounds.combined_right_adjustment e x y w n (i + 1) ≤ max (langlands_T_sequence_bounds.combined_right_adjustment e x y w n i) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [← (langlands_T_sequence_bounds.max_difference_identification H (i + 1) hi).2, ← (langlands_T_sequence_bounds.max_difference_identification H i (by omega)).2]
    exact le_max_of_le_left (max_le_max (sub_le_sub_right (nonincreasing_error_bound_vanishing_sequences_3 H hi) _) le_rfl)
  · rw [vanishes_beyond_n_error_bound_vanishing_sequences_8 H hi]
    exact le_max_right _ _

theorem upper_bound_error_bound_vanishing_sequences_3 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    langlands_T_sequence_bounds.combined_left_adjustment e x y w n i ≤ S + 1 + n := by
  have h0 := n_le_S_plus_one_plus_n H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (langlands_T_sequence_bounds.max_difference_identification H i hi).1]
    have h1 := upper_bound_error_bound_vanishing_sequences_2 H hS i
    unfold langlands_T_sequence_bounds.coefficient_true_branch
    exact max_le (by linarith [H.chain_edge_lengths_positive]) (S_plus_one_plus_n_nonneg H hS)
  · rw [vanishes_beyond_n_error_bound_vanishing_sequences_7 H hi]
    exact S_plus_one_plus_n_nonneg H hS

theorem upper_bound_error_bound_vanishing_sequences_4 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    langlands_T_sequence_bounds.combined_right_adjustment e x y w n i ≤ S + 1 + n := by
  have h0 := n_le_S_plus_one_plus_n H hS
  rcases lt_or_ge i n with hi | hi
  · rw [← (langlands_T_sequence_bounds.max_difference_identification H i hi).2]
    have h1 := upper_bound_error_bound_vanishing_sequences_2 H hS i
    have h2 := (langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H i hi).2.2.1
    unfold langlands_T_sequence_bounds.coefficient_true_branch
    exact max_le (by linarith [H.chain_edge_lengths_positive]) (S_plus_one_plus_n_nonneg H hS)
  · rw [vanishes_beyond_n_error_bound_vanishing_sequences_8 H hi]
    exact S_plus_one_plus_n_nonneg H hS

theorem minus_half_step_bound_error_bound_vanishing_sequences_2 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then langlands_T_sequence_bounds.left_endpoint e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then langlands_T_sequence_bounds.left_endpoint e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [eq_shift_langlands_T_sequence_identities_2 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem minus_half_step_bound_error_bound_vanishing_sequences_3 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then langlands_T_sequence_bounds.max_of_equivariance_maps e x y w n (i + 1) - 1 / 2 else 0) ≤
      max (if i < n then langlands_T_sequence_bounds.max_of_equivariance_maps e x y w n i - 1 / 2 else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    exact le_max_of_le_left (by linarith [nonincreasing_error_bound_vanishing_sequences_3 H hi])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem c_prime_step_bound (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (i : ℕ) :
    (if i + 1 < n then langlands_T_sequence_bounds.c' e x y w n (i + 1) else 0) ≤
      max (if i < n then langlands_T_sequence_bounds.c' e x y w n i else 0) 0 := by
  rcases lt_or_ge (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i < n by omega)]
    unfold langlands_T_sequence_bounds.c'
    exact le_max_of_le_left (by linarith [p_sequence_nonincreasing H i, H.alternating_bilinear_form_antisymmetry (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 < n by omega)]
    exact le_max_right _ _

theorem a_prime_shift_bound (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (i : ℕ) :
    (if i + 1 ≤ n then langlands_T_sequence_bounds.a' e x y w n (i + 1) else 0) ≤
      max (if i ≤ n then langlands_T_sequence_bounds.a' e x y w n i else 0) 0 := by
  rcases le_or_gt (i + 1) n with hi | hi
  · rw [if_pos hi, if_pos (show i ≤ n by omega)]
    unfold langlands_T_sequence_bounds.a'
    exact le_max_of_le_left (by linarith [q_sequence_nonincreasing H i, H.alternating_bilinear_form_antisymmetry (Nat.le_succ i)])
  · rw [if_neg (show ¬ i + 1 ≤ n by omega)]
    exact le_max_right _ _

theorem minus_half_bound_error_bound_vanishing_sequences_2 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then langlands_T_sequence_bounds.left_endpoint e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := n_le_S_plus_one_plus_n H hS
  split_ifs with hi
  · linarith [upper_bound_error_bound_vanishing_sequences_2 H hS i]
  · exact S_plus_one_plus_n_nonneg H hS

theorem minus_half_bound_error_bound_vanishing_sequences_3 (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then langlands_T_sequence_bounds.max_of_equivariance_maps e x y w n i - 1 / 2 else 0) ≤ S + 1 + n := by
  have h0 := n_le_S_plus_one_plus_n H hS
  split_ifs with hi
  · linarith [upper_bound_error_bound_vanishing_sequences_2 H hS i, (langlands_T_sequence_bounds.sequence_bounds_and_monotonicity H i hi).2.2.1]
  · exact S_plus_one_plus_n_nonneg H hS

theorem le_A_V_K (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i < n then langlands_T_sequence_bounds.c' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := n_le_S_plus_one_plus_n H hS
  split_ifs with hi
  · unfold langlands_T_sequence_bounds.c'
    linarith [hS i, (langlands_T_sequence_bounds.q_p_chain_of_inequalities H i).2.2.1]
  · exact S_plus_one_plus_n_nonneg H hS

theorem a_prime_bound (H : langlands_T_sequence_bounds.lie_submodule_congruence_data e x y w n i₀) (hS : ∀ i, w i ≤ S) (i : ℕ) :
    (if i ≤ n then langlands_T_sequence_bounds.a' e x y w n i else 0) ≤ S + 1 + n := by
  have h0 := n_le_S_plus_one_plus_n H hS
  split_ifs with hi
  · exact a_prime_upper_bound H hS i
  · exact S_plus_one_plus_n_nonneg H hS

end Point

end additive_combinatorics_sieve.error_bound_vanishing_sequences
