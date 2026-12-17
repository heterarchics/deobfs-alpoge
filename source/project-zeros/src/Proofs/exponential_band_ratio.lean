module
public import Proofs.step_count_height_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.exponential_band_ratio_monotonicity

open spectral_character_approximation.main_sieve_estimate

open Classical

theorem scale_invariant_exponential_band_ratio_monotonicity_2 {h β : ℝ} {r : ℕ} (hh : 0 < h) (b c : ℝ) (l : ℕ) (E : ℝ) :
    calculate_ratio_term h β r b c l (h * E) = calculate_ratio_term 1 β r b c l E := by
  unfold calculate_ratio_term scaled_height
  rw [show 7 / 5 * h * b = h * (7 / 5 * 1 * b) by ring, ← mul_min_of_nonneg _ _ hh.le,
    show 6 * (h * min (7 / 5 * 1 * b) E) - 3 * (7 / 5 * h) * b - 2 * (h * E) =
      h * (6 * min (7 / 5 * 1 * b) E - 3 * (7 / 5 * 1) * b - 2 * E) by ring,
    show ∀ X : ℝ, max 0 (h * X) = h * max 0 X from fun X => by
      rw [mul_max_of_nonneg _ _ hh.le, mul_zero]]
  rw [show ∀ X Y Z : ℝ, 3 * (7 / 5 * h) * X + h * Y * Z = h * (3 * (7 / 5 * 1) * X + Y * Z) from
      fun X Y Z => by ring,
    show 3 * (7 / 5 * h) * (total_step_count β r : ℝ) = h * (3 * (7 / 5 * 1) * total_step_count β r) by ring,
    mul_div_mul_left _ _ hh.ne']

theorem scale_invariant_exponential_band_ratio_monotonicity_3 {h η β : ℝ} (hh : 0 < h) (k : ℤ) : exponential_in_beta_band h η β k ↔ exponential_in_beta_band 1 η β k := by
  simp only [exponential_in_beta_band, scaled_height, exponential_scale, mul_one, one_mul]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, ?_⟩ <;> nlinarith

theorem index_range_and_property {h η β : ℝ} (hh : 0 < h) (hη : 0 < η) (hβ' : β ≤ 1 / 20) {k : ℤ}
    (hk : exponential_in_beta_band h η β k) :
    0 < k ∧ 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 ∧ k < log_two_over_eta_ceil η := by
  rw [scale_invariant_exponential_band_ratio_monotonicity_3 hh] at hk
  simp only [exponential_in_beta_band, scaled_height, exponential_scale, one_mul] at hk
  obtain ⟨h1, h2⟩ := hk
  have e1 : (1.33 : ℝ) ≤ Real.exp (k * η) := by norm_num at h1 ⊢; linarith
  have e2 : Real.exp ((k + 1) * η) ≤ 1.47 := by norm_num at h2 ⊢; linarith
  have transition_matrix_existence : 0 < (k : ℝ) * η := by
    rw [← Real.one_lt_exp_iff]
    norm_num at e1; linarith
  have h_k_pos : (0 : ℝ) < k := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  refine ⟨by exact_mod_cast h_k_pos, e1, e2, ?_⟩
  have hlt : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    norm_num at e2; linarith
  unfold log_two_over_eta_ceil
  rw [Int.lt_ceil, lt_div_iff₀ hη]
  nlinarith

theorem monotone_in_b_ratio_term_properties {h β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ ceiling_step_count β r) (μ : ℝ) {b b' : ℝ}
    (hb : b ≤ b') : calculate_ratio_term h β r b (r * b) l μ ≤ calculate_ratio_term h β r b' (r * b') l μ := by
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  unfold calculate_ratio_term
  apply div_le_div_of_nonneg_right _ (by positivity)
  set a := scaled_height h
  have hab : a * b ≤ a * b' := mul_le_mul_of_nonneg_left hb ha.le
  have hm1 : min (a * b) μ ≤ min (a * b') μ := min_le_min_right _ hab
  have exponential_inverse_for_level_two : min (a * b') μ ≤ min (a * b) μ + a * (b' - b) := by
    rcases le_total (a * b) μ with h1 | h1
    · rw [min_eq_left h1]
      exact (min_le_left _ _).trans (by nlinarith)
    · rw [min_eq_right h1, min_eq_right (h1.trans hab)]
      nlinarith
  have hg : |max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ) - max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)|
      ≤ 3 * (a * (b' - b)) := by
    have habs := abs_max_sub_max_le_abs (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
      (6 * min (a * b) μ - 3 * a * b - 2 * μ) (0 : ℝ)
    rw [max_comm _ (0 : ℝ), max_comm _ (0 : ℝ)] at habs
    refine habs.trans ?_
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨hg1, hg2⟩ := abs_le.1 hg
  have hl' : (l : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hl
  have hd : 0 ≤ a * (b' - b) := mul_nonneg ha.le (sub_nonneg.2 hb)
  set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
  set M' := max 0 (6 * min (a * b') μ - 3 * a * b' - 2 * μ)
  rcases le_total 0 ((ceiling_step_count β r : ℝ) / 2 - l) with hs | hs
  · have := mul_nonneg (by linarith : 0 ≤ M' - M + 3 * (a * (b' - b))) hs
    have := mul_nonneg hd (by positivity : (0 : ℝ) ≤ r + l)
    nlinarith
  · have := mul_nonneg (by linarith : 0 ≤ 3 * (a * (b' - b)) - (M' - M)) (neg_nonneg.2 hs)
    have := mul_nonneg hd (by linarith : (0 : ℝ) ≤ r + ceiling_step_count β r - l + r)
    nlinarith

theorem antitone_in_nu_bounded_index_compression {h η β : ℝ} {r : ℕ} (hh : 0 < h) {l : ℕ} (hl : l ≤ ceiling_step_count β r) (k : ℤ) :
    Antitone fun ν => exponential_nilpotent h η β r l ν k := by
  intro ν ν' hνν'
  simp only [exponential_nilpotent]
  split_ifs with hI
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply monotone_in_b_ratio_term_properties hh hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hνν') (Nat.cast_nonneg _)
  · exact le_rfl

theorem nonneg_ratio_term_properties {β : ℝ} (h_delta_lt : β ≤ 4) (r : ℕ) : 0 ≤ fractional_weight β r := by
  unfold fractional_weight
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)

theorem vanishes_large_nu {h η β : ℝ} {r : ℕ} (hh : 0 < h) (h_delta_lt : β ≤ 4) (l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : exponential_nilpotent h η β r l ν k = 0 := by
  simp only [exponential_nilpotent]
  split_ifs with hI
  · rw [Real.toNNReal_eq_zero]
    have hθ := nonneg_ratio_term_properties h_delta_lt r
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have h0 : total_step_count β 0 = 0 := by simp [total_step_count, ceiling_step_count]
      simpa [calculate_ratio_term, h0] using hθ
    · have hμ : 0 < exponential_scale h η k := by unfold exponential_scale; positivity
      have hb : max 0 (1 - (ν : ℝ) /     r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, one_le_div (by   exact_mod_cast hr)]
        exact_mod_cast hν
      rw [hb]
      have hz : calculate_ratio_term h β r 0 (r * 0) l (exponential_scale h η k) = 0 := by
        unfold calculate_ratio_term
        simp only [mul_zero, zero_div,   add_zero, min_eq_left hμ.le, zero_sub]
        rw [max_eq_left (by linarith)]
        simp
      linarith
  · rfl

theorem upper_bound_one_bounded_index_compression_3 {h η β : ℝ} {r : ℕ} (hh : 0 < h) (h_c_le_beta : β ≤ 3) (hr : 1 ≤ r)
    (l ν : ℕ) (k : ℤ) : exponential_nilpotent h η β r l ν k ≤ 1 := by
  simp only [exponential_nilpotent]
  split_ifs with hI
  · rw [Real.toNNReal_le_one]
    have ha : 0 < scaled_height h := by unfold scaled_height; positivity
    have hμ : 0 < exponential_scale h η k := by unfold exponential_scale; positivity
    have h_valuation_eq_2 : exponential_scale h η k ≤ scaled_height h * (1 + β) := hI.2
    have hρ : (0 : ℝ) < total_step_count β r := by
      unfold total_step_count; have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      push_cast; positivity
    set a := scaled_height h
    set μ := exponential_scale h η k
    set b := max 0 (1 - (ν : ℝ) / r)
    have corollary_Q : 0 ≤ b := le_max_left _ _
    have hb1 : b ≤ 1 := max_le zero_le_one (by
      have : 0 ≤ (ν : ℝ) / r := by positivity
      linarith)
    have hA : 0 < 3 * a * total_step_count β r := by positivity
    have theta_le_ssup : fractional_weight β r * (3 * a * total_step_count β r) = (2 - β / 2) * ceiling_step_count β r * a := by
      unfold fractional_weight; field_simp
    set M := max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ)
    have omega1_relation : 0 ≤ M := le_max_left _ _
    have h_four_m_le_mu : M ≤ μ := by
      apply max_le hμ.le
      rcases le_total (a * b) μ with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1]; linarith
    have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hr' : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
    have h_r_le_r_prime : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have h1 : M * ((ceiling_step_count β r : ℝ) / 2 - l) ≤ M * ((ceiling_step_count β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) omega1_relation
    have h2 : M * ((ceiling_step_count β r : ℝ) / 2) ≤ μ * ((ceiling_step_count β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right h_four_m_le_mu (by positivity)
    have h3 : μ * ((ceiling_step_count β r : ℝ) / 2) ≤ a * (1 + β) * ((ceiling_step_count β r : ℝ) / 2) :=
      mul_le_mul_of_nonneg_right h_valuation_eq_2 (by positivity)
    have h4 : 3 * a * (r * b + ceiling_step_count β r * b / 2) ≤ 3 * a * (r + ceiling_step_count β r / 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    have h5 : 0 ≤ (3 - β) * (a * ceiling_step_count β r) := mul_nonneg (by linarith) (by positivity)
    have reduction_coordinate_height_dichotomy : 0 ≤ a * r := by positivity
    unfold calculate_ratio_term
    rw [sub_le_iff_le_add, div_le_iff₀ hA, add_mul, theta_le_ssup]
    unfold total_step_count
    push_cast
    nlinarith
  · exact zero_le_one

theorem nonzero_implies_exponential_band_ratio_monotonicity {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (kernel_nonzero_2 : exponential_nilpotent h η β r l ν k ≠ 0) : exponential_in_beta_band h η β k := by
  by_contra hI
  exact kernel_nonzero_2 (by simp [exponential_nilpotent, hI])

theorem filter_card_iff_antitone {r : ℕ} {p : ℕ → Prop} [DecidablePred p]
    (h_equiv_2 : ∀ ν ν', ν' ≤ ν → p ν → p ν') (hlt : ∀ ν, p ν → ν < r) (ν : ℕ) :
    p ν ↔ ν < ((Finset.range r).filter p).card := by
  constructor
  · intro hc
    have hsub : Finset.range (ν + 1) ⊆ (Finset.range r).filter p := by
      intro ν' hν'
      rw [Finset.mem_range] at hν'
      have := h_equiv_2 ν ν' (Nat.lt_succ_iff.1 hν') hc
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hlt _ this), this⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega
  · intro hν
    by_contra hc
    have hsub : (Finset.range r).filter p ⊆ Finset.range ν := by
      intro ν' hν'
      rw [Finset.mem_range]
      by_contra independent_on_Z
      exact hc (h_equiv_2 ν' ν (not_lt.1 independent_on_Z) (Finset.mem_filter.1 hν').2)
    have := Finset.card_le_card hsub
    rw [Finset.card_range] at this
    omega


end spectral_character_approximation.exponential_band_ratio_monotonicity
