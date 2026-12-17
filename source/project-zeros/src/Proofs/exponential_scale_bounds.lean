module
public import Proofs.bounded_index_compression

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression

open additive_combinatorics_sieve spectral_character_approximation.subexponential_matrix spectral_character_approximation.main_sieve_estimate

theorem linear_in_h (h η : ℝ) (k : ℤ) : exponential_scale h η k = h * exponential_scale 1 η k := by
  simp [exponential_scale]

theorem scale_h_bounded_index_compression_2 {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) (b c : ℝ) (l : ℕ) (t : ℝ) :
    calculate_ratio_term h β r b c l (h * t) = calculate_ratio_term 1 β r b c l t := by
  unfold calculate_ratio_term scaled_height
  have h1 : min (7 / 5 * h * b) (h * t) = h * min (7 / 5 * 1 * b) t := by
    rw [mul_min_of_nonneg _ _ hh.le]; ring_nf
  have h2 : max 0 (6 * (h * min (7 / 5 * 1 * b) t) - 3 * (7 / 5 * h) * b - 2 * (h * t)) =
      h * max 0 (6 * min (7 / 5 * 1 * b) t - 3 * (7 / 5 * 1) * b - 2 * t) := by
    rw [mul_max_of_nonneg _ _ hh.le]; ring_nf
  rw [h1, h2]
  rcases eq_or_ne ((total_step_count β r : ℕ) : ℝ) 0 with hρ | hρ
  · simp [hρ]
  · rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero three_ne_zero (mul_ne_zero (by norm_num) hh.ne')) hρ)
      (mul_ne_zero (by norm_num) hρ)]
    ring

theorem scale_h_iff {h : ℝ} (hh : 0 < h) (η β : ℝ) (k : ℤ) : exponential_in_beta_band h η β k ↔ exponential_in_beta_band 1 η β k := by
  unfold exponential_in_beta_band scaled_height exponential_scale
  constructor
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith
  · rintro ⟨h1, h2⟩
    constructor <;> nlinarith

theorem scale_h_bounded_index_compression_3 {h : ℝ} (hh : 0 < h) (η β : ℝ) (r l : ℕ) : exponential_nilpotent h η β r l = exponential_nilpotent 1 η β r l := by
  funext ν k
  unfold exponential_nilpotent
  rw [linear_in_h h η k, scale_h_bounded_index_compression_2 hh]
  by_cases hk : exponential_in_beta_band 1 η β k
  · simp only [(scale_h_iff hh η β k).2 hk, hk, ↓reduceIte]
  · have hk' : ¬exponential_in_beta_band h η β k := fun h' => hk ((scale_h_iff hh η β k).1 h')
    simp only [hk', hk, ↓reduceIte]

theorem monotone_in_b_ratio_term_properties {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ ceiling_step_count β r) {b₁ b₂ : ℝ}
    (hb : b₁ ≤ b₂) (μ : ℝ) :
    calculate_ratio_term h β r b₁ (r * b₁) l μ ≤ calculate_ratio_term h β r b₂ (r * b₂) l μ := by
  unfold calculate_ratio_term
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  set a := scaled_height h
  have hl' : (l : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hl
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hd : |(ceiling_step_count β r : ℝ) / 2 - l| ≤ (ceiling_step_count β r : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : a * b₁ ≤ a * b₂ := mul_le_mul_of_nonneg_left hb ha.le
  have m1 : min (a * b₁) μ ≤ min (a * b₂) μ := min_le_min_right _ hab
  have double_poly_map : min (a * b₂) μ ≤ min (a * b₁) μ + (a * b₂ - a * b₁) := by
    rcases min_cases (a * b₁) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
      linarith [min_le_left (a * b₂) μ, min_le_right (a * b₂) μ]
  have hg : |(6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := abs_le.mpr ⟨by linarith, by linarith⟩
  have hG : |max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) - max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)| ≤
      3 * (a * b₂ - a * b₁) := by
    rw [max_comm 0, max_comm 0]; exact (abs_max_sub_max_le_abs _ _ _).trans hg
  have hP := neg_abs_le ((max 0 (6 * min (a * b₂) μ - 3 * a * b₂ - 2 * μ) -
      max 0 (6 * min (a * b₁) μ - 3 * a * b₁ - 2 * μ)) * ((ceiling_step_count β r : ℝ) / 2 - l))
  rw [abs_mul] at hP
  have h3 := mul_le_mul hG hd (abs_nonneg _) (by linarith)
  have h0 : 0 ≤ a * r * (b₂ - b₁) := mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg r)) (by linarith)
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem nonneg_ratio_term_properties {β : ℝ} (hβ : β ≤ 4) (r : ℕ) : 0 ≤ fractional_weight β r := by
  unfold fractional_weight
  exact div_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by positivity)


theorem calculate_ratio_term_upper_bound {h : ℝ} (hh : 0 < h) (β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ ceiling_step_count β r) {b : ℝ}
    (hb1 : b ≤ 1) (μ : ℝ) : calculate_ratio_term h β r b (r * b) l μ ≤ 1 := by
  unfold calculate_ratio_term
  have ha : 0 < scaled_height h := by unfold scaled_height; positivity
  set a := scaled_height h
  have hl' : (l : ℝ) ≤ ceiling_step_count β r := by exact_mod_cast hl
  have h_last_bound_3 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have r_nonneg : (0 : ℝ) ≤ ceiling_step_count β r := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hg : 6 * min (a * b) μ - 3 * a * b - 2 * μ ≤ a * b := by
    rcases min_cases (a * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hab : a * b ≤ a := mul_le_of_le_one_right ha.le hb1
  have hG : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) ≤ a :=
    max_le ha.le (hg.trans hab)
  have h_min_spec : 0 ≤ max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) := le_max_left _ _
  have hd : max 0 (6 * min (a * b) μ - 3 * a * b - 2 * μ) * ((ceiling_step_count β r : ℝ) / 2 - l) ≤
      a * ((ceiling_step_count β r : ℝ) / 2) :=
    (mul_le_mul_of_nonneg_left (by linarith) h_min_spec).trans (mul_le_mul_of_nonneg_right hG (by positivity))
  have e1 : a * r * b ≤ a * r := mul_le_of_le_one_right (by positivity) hb1
  have e2 : a * (ceiling_step_count β r : ℝ) * b ≤ a * ceiling_step_count β r := mul_le_of_le_one_right (by positivity) hb1
  have hρ : ((total_step_count β r : ℕ) : ℝ) = ceiling_step_count β r + 2 * r := by simp [total_step_count]
  apply div_le_one_of_le₀ _ (by positivity)
  rw [hρ]
  nlinarith [mul_nonneg ha.le r_nonneg, mul_nonneg ha.le hr0]

theorem upper_bound_one_bounded_index_compression_3 {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r : ℕ) {l : ℕ} (hl : l ≤ ceiling_step_count β r)
    (ν : ℕ) (k : ℤ) : exponential_nilpotent h η β r l ν k ≤ 1 := by
  unfold exponential_nilpotent
  split_ifs
  · rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_one]
    have hb1 : max 0 (1 - (ν : ℝ) / r) ≤ 1 :=
      max_le (by norm_num) (sub_le_self _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have := calculate_ratio_term_upper_bound hh β r hl hb1 (exponential_scale h η k)
    linarith [nonneg_ratio_term_properties hβ r]
  · exact zero_le_one

theorem antitone_in_nu_bounded_index_compression {h : ℝ} (hh : 0 < h) (η β : ℝ) (r : ℕ) {l : ℕ} (hl : l ≤ ceiling_step_count β r) (k : ℤ) :
    Antitone fun ν => exponential_nilpotent h η β r l ν k := by
  intro ν₁ ν₂ hν
  simp only [exponential_nilpotent]
  split_ifs
  · apply Real.toNNReal_le_toNNReal
    apply sub_le_sub_right
    apply monotone_in_b_ratio_term_properties hh β r hl
    apply max_le_max le_rfl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (by exact_mod_cast hν) (Nat.cast_nonneg _)
  · exact le_rfl

theorem vanishes_large_nu {h : ℝ} (hh : 0 < h) (η : ℝ) {β : ℝ} (hβ : β ≤ 4) (r l : ℕ) {ν : ℕ} (hν : r ≤ ν)
    (k : ℤ) : exponential_nilpotent h η β r l ν k = 0 := by
  unfold exponential_nilpotent
  split_ifs
  · rw [Real.toNNReal_eq_zero, sub_nonpos]
    have hθ := nonneg_ratio_term_properties hβ r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : total_step_count β 0 = 0 := by simp [total_step_count, ceiling_step_count]
      simp [calculate_ratio_term, h0, hθ]
    · have hb : max 0 (1 - (ν : ℝ) / r) = 0 := by
        apply max_eq_left
        rw [sub_nonpos, le_div_iff₀ (by exact_mod_cast hr), one_mul]
        exact_mod_cast hν
      rw [hb]
      have hμ : 0 < exponential_scale h η k := by unfold exponential_scale; exact mul_pos hh (Real.exp_pos _)
      have hz : calculate_ratio_term h β r 0 (r * 0) l (exponential_scale h η k) = 0 := by
        unfold calculate_ratio_term
        rw [mul_zero, mul_zero, mul_zero, min_eq_left hμ.le, max_eq_left (by linarith)]
        simp
      rw [hz]; exact hθ
  · rfl

theorem nonzero_implies_bounded_index_compression {h η β : ℝ} {r l ν : ℕ} {k : ℤ} (hP : exponential_nilpotent h η β r l ν k ≠ 0) : exponential_in_beta_band h η β k := by
  by_contra hk
  exact hP (by simp only [exponential_nilpotent, hk, ↓reduceIte])

theorem exp_bounds_under {η β : ℝ} (hβ : β ≤ 1 / 20) {k : ℤ} (hk : exponential_in_beta_band 1 η β k) :
    1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47 := by
  obtain ⟨h1, h2⟩ := hk
  simp only [scaled_height, exponential_scale] at h1 h2
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith

theorem exp_gt_one_implies_nonneg_k {η : ℝ} (hη : 0 < η) {k : ℤ} (h1 : 1 < Real.exp (k * η)) : 0 ≤ k := by
  by_contra hk
  rw [not_le] at hk
  have h2 : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk.le) hη.le
  have h3 := Real.exp_le_one_iff.mpr h2
  linarith

theorem exp_bound_implies_k_lt_threshold {η : ℝ} (hη : 0 < η) {k : ℤ} (h2 : Real.exp ((k + 1) * η) < 2) : k < log_two_over_eta_ceil η := by
  unfold log_two_over_eta_ceil
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr h2
  have h4 : (k : ℝ) + 1 < Real.log 2 / η := (lt_div_iff₀ hη).mpr h3
  exact Int.lt_ceil.mpr (by linarith)

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression
