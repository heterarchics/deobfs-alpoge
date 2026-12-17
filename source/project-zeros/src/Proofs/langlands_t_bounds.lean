module
public import Proofs.filtration_sequence_bounds

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.langlands_T_sequence_bounds

open scoped BigOperators

variable {e al build_lattice_element : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

namespace langlands_T_sequence_identities

theorem max_expression_equals_target (h : hypotheses e al build_lattice_element ω n i₀) : max (a' e al build_lattice_element ω n 0 - sigma_r_V e) 0 = combined_left_adjustment e al build_lattice_element ω n 0 := by
  have hq := q_nonneg_langlands_T_sequence_identities h 0
  have hw := h.omega_nonneg 0
  have he := h.linear_log_cubic_bound
  have hg := le_max_right (combined_subspace al build_lattice_element) 0
  have valuation_subring_integral : T e al build_lattice_element ω 0 = min ((1 - max (combined_subspace al build_lattice_element) 0) / 2) (ω 0 + 1 - sigma_r_V e) := by
    rw [← t_zero_formula]
    rfl
  unfold combined_left_adjustment p delta_i left_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.scaled_error_bound_gamma iterate_step_gap_bounds.fin_pred
  rw [if_pos rfl, valuation_subring_integral]
  unfold a' sigma_r_V
  rw [max_eq_left (by linarith : (0 : ℝ) ≤ ω 0 + 1 + q e al build_lattice_element ω n 0 - (1 / 2 + e))]
  rcases le_or_gt (ω 0 + max (combined_subspace al build_lattice_element) 0 / 2 - e) 0 with hc | hc
  · rw [min_eq_right (by linarith : ω 0 + 1 - (1 / 2 + e) ≤ (1 - max (combined_subspace al build_lattice_element) 0) / 2),
      max_eq_right (by linarith : (ω 0 + max (combined_subspace al build_lattice_element) 0 + ω 0) / 2 - e ≤ 0)]
    ring
  · rw [min_eq_left (by linarith : (1 - max (combined_subspace al build_lattice_element) 0) / 2 ≤ ω 0 + 1 - (1 / 2 + e)),
      max_eq_left (by linarith : (0 : ℝ) ≤ (ω 0 + max (combined_subspace al build_lattice_element) 0 + ω 0) / 2 - e)]
    ring

theorem positivity_and_T_formula (h : hypotheses e al build_lattice_element ω n i₀) (i : ℕ) (hb : right_gap_positive_part_langlands_T_sequence_bounds e ω i < left_gap_positive_part_langlands_T_sequence_bounds e al build_lattice_element ω i) :
    0 < combined_subspace al build_lattice_element ∧ T e al build_lattice_element ω i = 1 - al + build_lattice_element := by
  have hY : 0 ≤ right_gap_positive_part_langlands_T_sequence_bounds e ω i := le_max_right _ _
  have hX : 0 < (iterate_step_gap_bounds.fin_pred (combined_subspace al build_lattice_element) ω i + ω i) / 2 - e := by
    have h1 : 0 < left_gap_positive_part_langlands_T_sequence_bounds e al build_lattice_element ω i := hY.trans_lt hb
    unfold left_gap_positive_part_langlands_T_sequence_bounds iterate_step_gap_bounds.scaled_error_bound_gamma at h1
    rcases lt_max_iff.mp h1 with h2 | h2
    · exact h2
    · exact absurd h2 (lt_irrefl 0)
  have hP : 2 * e < iterate_step_gap_bounds.fin_pred (combined_subspace al build_lattice_element) ω i + ω i := by linarith
  have he := h.chain_edge_lengths_positive
  have hg : 0 < combined_subspace al build_lattice_element := by
    by_contra hc
    push_neg at hc
    have hmono : Monotone ω := monotone_nat_of_le_succ fun j => by
      have := h.h_om_monotone j
      rw [max_eq_right hc] at this
      linarith
    have hz : ∀ j, ω j = 0 := fun j =>
      le_antisymm ((hmono (Nat.le_add_right j i₀)).trans (h.commuting_element_orthogonality _ (Nat.le_add_left i₀ j)).le)
        (h.omega_nonneg j)
    have hp : iterate_step_gap_bounds.fin_pred (combined_subspace al build_lattice_element) ω i = 0 := by
      unfold iterate_step_gap_bounds.fin_pred
      split_ifs
      · rw [hz 0, max_eq_right hc]
        ring
      · exact hz _
    rw [hp, hz i] at hP
    linarith
  have h_nonzero_points_sum : min_half_one_minus_al_plus_w al build_lattice_element = 1 - al + build_lattice_element := by
    rw [t_zero_formula, max_eq_left hg.le]
    unfold combined_subspace
    ring
  refine ⟨hg, ?_⟩
  have h0 : e - combined_subspace al build_lattice_element / 2 ≤ ω 0 := by
    cases i with
    | zero =>
      unfold iterate_step_gap_bounds.fin_pred at hP
      rw [if_pos rfl, max_eq_left hg.le] at hP
      linarith
    | succ j =>
      unfold iterate_step_gap_bounds.fin_pred at hP
      rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
      have := h.alternating_bilinear_form_antisymmetry (Nat.zero_le j)
      have := h.alternating_bilinear_form_antisymmetry (Nat.zero_le (j + 1))
      linarith
  have valuation_subring_integral : T e al build_lattice_element ω 0 = 1 - al + build_lattice_element := by
    have h1 : min_half_one_minus_al_plus_w al build_lattice_element ≤ ω 0 + 1 - sigma_r_V e := by
      rw [h_nonzero_points_sum]
      unfold combined_subspace at h0
      unfold sigma_r_V
      linarith
    simp only [T]
    rw [min_eq_left h1, h_nonzero_points_sum]
  have step : ∀ l, l + 1 ≤ i → 2 * e ≤ ω l + ω (l + 1) := by
    intro l hl
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    unfold iterate_step_gap_bounds.fin_pred at hP
    rw [if_neg (Nat.add_one_ne_zero j), Nat.add_sub_cancel] at hP
    have := h.alternating_bilinear_form_antisymmetry (show l ≤ j by omega)
    have := h.alternating_bilinear_form_antisymmetry (show l + 1 ≤ j + 1 by omega)
    linarith
  have cubic_diophantine_bound_for_helper_fn : ∀ l, l ≤ i → T e al build_lattice_element ω l = 1 - al + build_lattice_element := by
    intro l
    induction l with
    | zero => exact fun _ => valuation_subring_integral
    | succ l ih =>
      intro hl
      have hs := step l hl
      have hc := ih (by omega)
      have h1 : T e al build_lattice_element ω l ≤ T e al build_lattice_element ω l + ω l + ω (l + 1) - 2 * e := by linarith
      have h2 : (0 : ℝ) ≤ 1 - al + build_lattice_element := by
        have := h.monotone_nat_index
        have := h.pos_lattice_elem
        linarith
      rw [t_recurrence h l, min_eq_left h1, hc, max_eq_right h2]
  exact cubic_diophantine_bound_for_helper_fn i le_rfl

theorem decomposition_of_d (i : ℕ) :
    d e al build_lattice_element ω n i = delta_i e al build_lattice_element ω i + 2 * f_i e al build_lattice_element ω i + (left_gap_positive_part_langlands_T_sequence_bounds e al build_lattice_element ω i - right_gap_positive_part_langlands_T_sequence_bounds e ω i) := by
  unfold d combined_left_adjustment combined_right_adjustment p
  ring

theorem max_min_identity_with_constraints {T κ τ Δ al build_lattice_element g : ℝ} (hτ : τ = T - κ)
    (hκ : (al - build_lattice_element < T ∧ κ = T) ∨ (T ≤ al - build_lattice_element ∧ κ = min T build_lattice_element))
    (h_ne_zero_right : 0 ≤ Δ) (delta_le_g : Δ ≤ g) (hg : g = max (2 * al - 1 - 2 * build_lattice_element) 0)
    (hT : T ≤ 1 - al + build_lattice_element) (distrib_eq : 0 < Δ → T = 1 - al + build_lattice_element) (hd : τ + 2 * κ + Δ ≤ 1) (implies_hecke_eigenvec_and_sl2_triple_3 : al ≤ 1) :
    max (2 * min (τ + 2 * κ + Δ) al - (τ + 2 * κ + Δ) - 2 * build_lattice_element) 0 = τ + Δ ∧
      (0 < τ → κ = build_lattice_element ∧ τ + 2 * κ + Δ ≤ al) := by
  rcases hκ with ⟨hc, hk⟩ | ⟨hc, hk⟩
  · have g_nonzero_tau : τ = 0 := by
      rw [hτ, hk]
      ring
    have h_cond : g ≤ 0 := by
      rw [hg]
      exact max_le (by linarith) le_rfl
    have h_denom_bound : Δ = 0 := by linarith
    have hm := min_le_right (τ + 2 * κ + Δ) al
    refine ⟨(max_eq_right ?_).trans ?_, fun ht => absurd ht (by rw [g_nonzero_tau]; exact lt_irrefl 0)⟩
    · linarith
    · linarith
  · rcases le_or_gt T build_lattice_element with h_cd_positive | h_cd_positive
    · have hk' : κ = T := by rw [hk, min_eq_left h_cd_positive]
      have g_nonzero_tau : τ = 0 := by
        rw [hτ, hk']
        ring
      have h_sum_le_al : τ + 2 * κ + Δ ≤ al := by
        rcases h_ne_zero_right.lt_or_eq with hp | hz
        · have := distrib_eq hp
          linarith
        · rw [g_nonzero_tau, hk', ← hz]
          linarith
      rw [min_eq_left h_sum_le_al]
      refine ⟨?_, fun ht => absurd ht (by rw [g_nonzero_tau]; exact lt_irrefl 0)⟩
      rcases h_ne_zero_right.lt_or_eq with hp | hz
      · have := distrib_eq hp
        refine (max_eq_left ?_).trans ?_
        · linarith
        · linarith
      · refine (max_eq_right ?_).trans ?_
        · linarith
        · linarith
    · have hk' : κ = build_lattice_element := by rw [hk, min_eq_right h_cd_positive.le]
      have h_sum_le_al : τ + 2 * κ + Δ  ≤ al := by
        rcases h_ne_zero_right.lt_or_eq with hp | hz
        · have h1 := distrib_eq hp
          have h2 : g = 2 * al      - 1 - 2 * build_lattice_element := by
            rw [hg]
            exact max_eq_left (by   linarith)
          rw [hτ, hk']
          linarith
        · rw [hτ, hk', ← hz]
          linarith
      rw [min_eq_left h_sum_le_al]
      refine ⟨(max_eq_left ?_).trans ?_, fun _ => ⟨hk', h_sum_le_al⟩⟩
      · rw [hτ, hk']
        linarith
      · rw [hτ, hk']
        ring

theorem max_identity_for_bounded_d (h : hypotheses e al build_lattice_element ω n i₀) (i : ℕ) (hd : d e al build_lattice_element ω n i ≤ 1) :
    max (2 * min (d e al build_lattice_element ω n i) al - d e al build_lattice_element ω n i - 2 * build_lattice_element) 0 =
        delta_i e al build_lattice_element ω i + (left_gap_positive_part_langlands_T_sequence_bounds e al build_lattice_element ω i - right_gap_positive_part_langlands_T_sequence_bounds e ω i) ∧
      (0 < delta_i e al build_lattice_element ω i → f_i e al build_lattice_element ω i = build_lattice_element ∧ d e al build_lattice_element ω n i ≤ al) := by
  rw [decomposition_of_d] at hd ⊢
  have hκ : (al - build_lattice_element < T e al build_lattice_element ω i ∧ f_i e al build_lattice_element ω i = T e al build_lattice_element ω i) ∨
      (T e al build_lattice_element ω i ≤ al - build_lattice_element ∧ f_i e al build_lattice_element ω i = min (T e al build_lattice_element ω i) build_lattice_element) := by
    unfold f_i
    split_ifs with hc
    · exact Or.inl ⟨hc, rfl⟩
    · exact Or.inr ⟨not_lt.mp hc, rfl⟩
  have hT : T e al build_lattice_element ω i ≤ 1 - al + build_lattice_element := by
    have := t_upper_bound h i
    have := le_max_left (combined_subspace al build_lattice_element) 0
    unfold combined_subspace at *
    linarith
  exact max_min_identity_with_constraints rfl hκ (sub_nonneg.mpr (sandwiches h i).1) (difference_bounded_by_max_expression h i).1 rfl hT
    (fun hp => (positivity_and_T_formula h i (by linarith)).2) hd h.monotone_nat_index

end langlands_T_sequence_identities

end additive_combinatorics_sieve.langlands_T_sequence_bounds
