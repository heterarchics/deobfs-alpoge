module
public import Proofs.depth_threshold_counting
public import Proofs.depth_level_set_volume

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open additive_combinatorics_sieve.iterate_step_gap_bounds MeasureTheory Set
open scoped ENNReal

def count_above_threshold_depth_threshold_counting (B₁ : ℕ) (c μ : ℝ) : ℕ := ((Finset.range (four_times_b_plus_one B₁)).filter fun i => c < weighted_log_sum_definition B₁ μ i).card

def threshold_time (B₁ : ℕ) (c μ : ℝ) : ℕ := max 1 (count_above_threshold_depth_threshold_counting B₁ c μ)

theorem index_below_count_satisfies_threshold {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (h : i < count_above_threshold_depth_threshold_counting B₁ c μ) :
    c < weighted_log_sum_definition B₁ μ i := by
  by_contra hle
  push_neg at hle
  have hsub : (Finset.range (four_times_b_plus_one B₁)).filter (fun j => c < weighted_log_sum_definition B₁ μ j) ⊆
      Finset.range i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    by_contra hji
    push_neg at hji
    exact absurd (lt_of_lt_of_le hj.2 (antitone_in_mu B₁ μ hji)) (not_lt.mpr hle)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h_factorization_13 : count_above_threshold_depth_threshold_counting B₁ c μ ≤ i := hcard
  omega

theorem satisfying_threshold_implies_below_count {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (hi : i < four_times_b_plus_one B₁)
    (h : c < weighted_log_sum_definition B₁ μ i) : i < count_above_threshold_depth_threshold_counting B₁ c μ := by
  have hsub : Finset.range (i + 1) ⊆
      (Finset.range (four_times_b_plus_one B₁)).filter (fun j => c < weighted_log_sum_definition B₁ μ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, lt_of_lt_of_le h (antitone_in_mu B₁ μ (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h_factorization_13 : i + 1 ≤ count_above_threshold_depth_threshold_counting B₁ c μ := hcard
  omega

theorem index_above_count_fails_threshold {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) {j : ℕ}
    (hj : count_above_threshold_depth_threshold_counting B₁ c μ ≤ j) : weighted_log_sum_definition B₁ μ j ≤ c := by
  by_contra hlt
  push_neg at hlt
  rcases lt_or_ge j (four_times_b_plus_one B₁) with hjm | hjm
  · have h_factorization_13 := satisfying_threshold_implies_below_count hjm hlt
    omega
  · have h4 : 4 ≤ four_times_b_plus_one B₁ := by unfold four_times_b_plus_one; omega
    have iterated_ratio_eq_g : (four_times_b_plus_one B₁ : ℝ) / 8 + 2 ≤ j := by
      have a : (4 : ℝ) ≤ four_times_b_plus_one B₁ := by exact_mod_cast h4
      have b : (four_times_b_plus_one B₁ : ℝ) ≤ j := by exact_mod_cast hjm
      linarith
    rw [vanishes_large_index_depth_threshold_counting hμ                  iterated_ratio_eq_g] at hlt
    linarith

theorem N_is_positive (B₁ : ℕ) : (0 : ℝ) < four_times_b_plus_one B₁ := by
  have h : 0 < four_times_b_plus_one B₁ := by unfold four_times_b_plus_one; omega
  exact_mod_cast h

theorem depth_upper_bound_via_count {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * count_above_threshold_depth_threshold_counting B₁ c μ ≤ depth (four_times_b_plus_one B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (four_times_b_plus_one B₁) c μ := ENNReal.toReal_nonneg
  rcases le_or_gt (count_above_threshold_depth_threshold_counting B₁ c μ) 6 with hk | hk
  · have reduction_coordinate_height_dichotomy : (count_above_threshold_depth_threshold_counting B₁ c μ : ℝ) ≤ 6 := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy hμ.le
    linarith
  · have h_index_bound_3 : 6 ≤ count_above_threshold_depth_threshold_counting B₁ c μ - 1 := by omega
    have hW : c < weighted_log_sum_definition B₁ μ (count_above_threshold_depth_threshold_counting B₁ c     μ - 1) := index_below_count_satisfies_threshold (by omega)
    have w_pos_3 : 0 < weighted_log_sum_definition B₁ μ (count_above_threshold_depth_threshold_counting B₁  c μ - 1) := lt_of_le_of_lt hc hW
    have h1 : ENNReal.ofReal c < ENNReal.ofReal  (weighted_log_sum_definition B₁ μ (count_above_threshold_depth_threshold_counting B₁ c μ - 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff w_pos_3).2 hW
    have h2 := threshold_le_measure_shifted_index hB₁ hμ h_index_bound_3
    have hcast : ((count_above_threshold_depth_threshold_counting B₁ c μ - 1 : ℕ) :     ℝ) = (count_above_threshold_depth_threshold_counting B₁ c μ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have reduction_coordinate_height_dichotomy : (6 : ℝ) ≤ ((count_above_threshold_depth_threshold_counting B₁ c μ - 1 : ℕ) : ℝ) := by exact_mod_cast h_index_bound_3
    have boolean_component_weight : 0 < (((count_above_threshold_depth_threshold_counting B₁ c μ - 1 : ℕ) : ℝ) - 5) * μ := mul_pos (by linarith) hμ
    have h3 := ofReal_lt_implies_depth_ge (N_is_positive                  B₁) boolean_component_weight (lt_of_lt_of_le h1 h2)
    rw [hcast] at h3
    linarith

theorem depth_upper_bound_via_clamped_count {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    depth (four_times_b_plus_one B₁) c μ ≤ μ * threshold_time B₁ c μ := by
  have hL : 1 ≤ threshold_time B₁ c μ := le_max_left _ _
  have hW : weighted_log_sum_definition B₁ μ (threshold_time B₁ c μ) ≤ c := index_above_count_fails_threshold hc hμ (le_max_right _ _)
  by_contra hlt
  push_neg at hlt
  have hL' : (1 : ℝ) ≤ threshold_time B₁ c μ := by exact_mod_cast hL
  have boolean_component_weight : 0 < (threshold_time B₁ c μ : ℝ) * μ := mul_pos (by linarith) hμ
  have h1 := depth_lt_implies_ofReal_lt (N_is_positive B₁) boolean_component_weight (by linarith)
  have h2 := measure_le_threshold_general_index hB₁ hμ hL
  have h3 : ENNReal.ofReal (weighted_log_sum_definition B₁ μ (threshold_time B₁ c μ)) ≤ ENNReal.ofReal c :=
    ENNReal.ofReal_le_ofReal hW
  exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans h3))

theorem clamped_count_lower_bound_on_depth {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * threshold_time B₁ c μ ≤ depth (four_times_b_plus_one B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (four_times_b_plus_one B₁) c μ := ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos (count_above_threshold_depth_threshold_counting B₁ c μ) with h0 | hpos
  · have hl : threshold_time B₁ c μ = 1 := by simp [threshold_time, h0]
    rw [hl]
    push_cast
    linarith
  · have hl : threshold_time B₁ c μ = count_above_threshold_depth_threshold_counting B₁ c μ := by
      unfold threshold_time
      exact max_eq_right hpos
    rw [hl]
    exact depth_upper_bound_via_count hB₁ hc hμ

theorem clamped_count_antitone_in_mu (B₁ : ℕ) (c : ℝ) : Antitone fun μ : ℝ => threshold_time B₁ c μ := by
  intro μ μ' h
  show max 1 (count_above_threshold_depth_threshold_counting B₁ c μ') ≤ max 1 (count_above_threshold_depth_threshold_counting B₁ c μ)
  apply max_le_max le_rfl
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (antitone_in_mu_at_index B₁ i h)⟩

theorem clamped_count_equals_one_large_mu {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : (four_times_b_plus_one B₁ : ℝ) / 3 ≤ μ) :
    threshold_time B₁ c μ = 1 := by
  have h0 : count_above_threshold_depth_threshold_counting B₁ c μ = 0 := by
    unfold count_above_threshold_depth_threshold_counting
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [vanishes_above_threshold_depth_threshold_counting hμ i]
    exact not_lt.mpr hc
  simp [threshold_time, h0]

theorem power_bound_U_sixty {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    (threshold_time B₁ c μ : ℝ) ≤ (four_times_b_plus_one B₁ : ℝ) / 8 + 3 := by
  have hsub : (Finset.range (four_times_b_plus_one B₁)).filter (fun i => c < weighted_log_sum_definition B₁ μ i) ⊆
      Finset.range ((B₁ + 6) / 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    have finrank_eq_3 : (i : ℝ) < (four_times_b_plus_one B₁ : ℝ) / 8 + 2 := by
      by_contra independent_on_Z
      push_neg at independent_on_Z
      have h0 := vanishes_large_index_depth_threshold_counting hμ independent_on_Z
      rw [h0] at hi
      linarith [hi.2]
    have hw : (four_times_b_plus_one B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold four_times_b_plus_one; push_cast; ring
    rw [hw] at finrank_eq_3
    have h2 : (2 * (i : ℝ)) < (B₁ : ℝ) + 5 := by linarith
    have h2' : 2 * i < B₁ + 5 := by exact_mod_cast h2
    omega
  have fiber_count_indexed : count_above_threshold_depth_threshold_counting B₁ c μ ≤ (B₁ + 6) / 2 := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact hcard
  have h_pos_zero_two : threshold_time B₁ c μ ≤ (B₁ + 6) / 2 := by
    unfold threshold_time
    exact max_le (by omega) fiber_count_indexed
  have h1 : (((B₁ + 6) / 2 : ℕ) : ℝ) ≤ ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
  have h2 : (threshold_time B₁ c μ : ℝ) ≤ (((B₁ + 6) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h_pos_zero_two
  have hw : (four_times_b_plus_one B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold four_times_b_plus_one; push_cast; ring
  rw [hw]
  have h_coeff_eq_15 : ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((B₁ : ℝ) + 6) / 2 := by push_cast; ring
  linarith

end additive_combinatorics_sieve.CoefficientData
