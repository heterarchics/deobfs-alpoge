module
public import Proofs.gamma_sequence_weight_bound

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open additive_combinatorics_sieve.iterate_step_gap_bounds MeasureTheory Set
open scoped ENNReal

def four_times_b_plus_one (B₁ : ℕ) : ℕ := 4 * (B₁ + 1)

def inverse_two_b_plus_two (B : ℕ) : ℝ := 1 / (2 * B + 2)

def ratio_b_plus_five (B : ℕ) : ℝ := ((B : ℝ) + 5) / ((B : ℝ) + 1)

def clamped_ratio_minus_correction (B₁ B : ℕ) (μ : ℝ) : ℝ := max (ratio_b_plus_five B - 4 * B * μ / four_times_b_plus_one B₁) 0

def weighted_log_sum_definition (B₁ : ℕ) (μ : ℝ) (i : ℕ) : ℝ :=
  ∑ B ∈ Finset.Icc 2 B₁,
    Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) * fold_list (clamped_ratio_minus_correction B₁ B μ) (inverse_two_b_plus_two B) (iterative_update_exists_gamma B) i

def six_log_four_b_plus_one (B₁ : ℕ) : ℝ := 6 * Real.log (four_times_b_plus_one B₁)

private lemma four_times_b_plus_one_cast (B₁ : ℕ) : (four_times_b_plus_one B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by
  unfold four_times_b_plus_one; push_cast; ring

private lemma N_is_positive (B₁ : ℕ) : (0 : ℝ) < four_times_b_plus_one B₁ := by
  rw [four_times_b_plus_one_cast]; positivity

private lemma inverse_two_b_plus_two_pos (B : ℕ) : 0 < inverse_two_b_plus_two B := by
  unfold inverse_two_b_plus_two; positivity

private lemma ratio_b_plus_five_pos (B : ℕ) : 0 < ratio_b_plus_five B := by
  unfold ratio_b_plus_five; positivity

private lemma ratio_b_plus_five_le_seven_thirds {B : ℕ} (hB : 2 ≤ B) : ratio_b_plus_five B ≤ 7 / 3 := by
  have log_height_bound_10 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  unfold ratio_b_plus_five
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma log_times_weight_nonneg (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) := by
  apply mul_nonneg
  · apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  · have := inverse_two_b_plus_two_pos B
    linarith

private lemma clamped_ratio_antitone_in_mu (B₁ B : ℕ) {μ ν : ℝ} (h : μ ≤ ν) :
    clamped_ratio_minus_correction B₁ B ν ≤ clamped_ratio_minus_correction B₁ B μ := by
  unfold clamped_ratio_minus_correction
  apply max_le_max _ le_rfl
  have : 4 * (B : ℝ) * μ / four_times_b_plus_one B₁ ≤ 4 * B * ν / four_times_b_plus_one B₁ := by gcongr
  linarith

private lemma sum_log_weighted_monotone (n : ℕ) :
    ∑ B ∈ Finset.Icc 2 n, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Finset.Icc_eq_empty (by norm_num)]
      simp only [Finset.sum_empty]
      apply Real.log_nonneg
      norm_num
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : Real.log ((n : ℝ) + 1) + Real.log (1 + 1 / ((n + 1 : ℕ) : ℝ)) =
          Real.log (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [← Real.log_mul h1.ne' (by positivity)]
        congr 1
        push_cast
        field_simp
      linarith

private lemma log_sum_le_log_four_b_plus_one (B₁ : ℕ) :
    ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) ≤ Real.log (four_times_b_plus_one B₁) := by
  refine (sum_log_weighted_monotone B₁).trans (Real.log_le_log (by positivity) ?_)
  rw [four_times_b_plus_one_cast]
  have : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg _
  linarith

private lemma core_real_part_bound (B₁ : ℕ) {B : ℕ} (hB : 2 ≤ B) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) *
        fold_list (clamped_ratio_minus_correction B₁ B μ) (inverse_two_b_plus_two B) (iterative_update_exists_gamma B) i ≤ Real.log (1 + 1 / (B : ℝ)) * 6 := by
  have he := inverse_two_b_plus_two_pos B
  have h_diag_bound_2 : 0 ≤ clamped_ratio_minus_correction B₁ B μ := le_max_right _ _
  have hden_2 : clamped_ratio_minus_correction B₁ B μ ≤ ratio_b_plus_five B := by
    unfold clamped_ratio_minus_correction
    apply max_le _ (ratio_b_plus_five_pos B).le
    have : 0 ≤ 4 * (B : ℝ) * μ / four_times_b_plus_one B₁ :=
      div_nonneg (mul_nonneg (by positivity) hμ) (Nat.cast_nonneg _)
    linarith
  have hτ := ratio_b_plus_five_le_seven_thirds hB
  have h1 := le_depth_threshold_counting h_diag_bound_2 he (iterative_update_exists_gamma B) i
  have h2 := upper_bound_depth_threshold_counting_3 h_diag_bound_2 he i
  have h_nonneg_product_28 : 0 ≤ 4 * inverse_two_b_plus_two B * (i : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg i)
  have h3 : max (clamped_ratio_minus_correction B₁ B μ - 4 * inverse_two_b_plus_two B * i) 0 ≤ clamped_ratio_minus_correction B₁ B μ :=
    max_le (by linarith) h_diag_bound_2
  have h5 : (max (clamped_ratio_minus_correction B₁ B μ - 4 * inverse_two_b_plus_two B * i) 0) ^ 2 ≤ 6 := by
    have := pow_le_pow_left₀ (le_max_right _ _) h3 2
    nlinarith
  have reduction_coordinate_height_dichotomy : 8 * inverse_two_b_plus_two B * fold_list (clamped_ratio_minus_correction B₁ B μ) (inverse_two_b_plus_two B) (iterative_update_exists_gamma B) i ≤ 6 := by
    have := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 8 * inverse_two_b_plus_two B)
    linarith
  have nonvanishing_log_representation : 0 ≤ Real.log (1 + 1 / (B : ℝ)) := by
    apply Real.log_nonneg
    have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
    linarith
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left reduction_coordinate_height_dichotomy nonvanishing_log_representation

theorem antitone_in_mu (B₁ : ℕ) (μ : ℝ) : Antitone (weighted_log_sum_definition B₁ μ) := by
  intro i j hij
  unfold weighted_log_sum_definition
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (antitone_depth_threshold_counting _ _ _ hij) (log_times_weight_nonneg B)

theorem antitone_in_mu_at_index (B₁ i : ℕ) : Antitone fun μ : ℝ => weighted_log_sum_definition B₁ μ i := by
  intro μ ν hμν
  unfold weighted_log_sum_definition
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (monotone_in_gamma_depth_threshold_counting _ _ (clamped_ratio_antitone_in_mu B₁ B hμν) i) (log_times_weight_nonneg B)

theorem bounded_by_threshold {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {μ : ℝ} (hμ : 0 ≤ μ) (i : ℕ) :
    weighted_log_sum_definition B₁ μ i ≤ six_log_four_b_plus_one B₁ := by
  unfold weighted_log_sum_definition six_log_four_b_plus_one
  calc ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * (8 * inverse_two_b_plus_two B) *
          fold_list (clamped_ratio_minus_correction B₁ B μ) (inverse_two_b_plus_two B) (iterative_update_exists_gamma B) i
      ≤ ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) * 6 := by
        apply Finset.sum_le_sum
        intro B hB
        exact core_real_part_bound B₁ (Finset.mem_Icc.mp hB).1 hμ i
    _ = 6 * ∑ B ∈ Finset.Icc 2 B₁, Real.log (1 + 1 / (B : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun B _ => by ring
    _ ≤ 6 * Real.log (four_times_b_plus_one B₁) := by
        have := log_sum_le_log_four_b_plus_one B₁
        linarith

theorem vanishes_above_threshold_depth_threshold_counting {B₁ : ℕ} {μ : ℝ} (hμ : (four_times_b_plus_one B₁ : ℝ) / 3 ≤ μ) (i : ℕ) :
    weighted_log_sum_definition B₁ μ i = 0 := by
  unfold weighted_log_sum_definition
  apply Finset.sum_eq_zero
  intro B hB
  have etale_lifting_3 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have hm := N_is_positive B₁
  have hγ : clamped_ratio_minus_correction B₁ B μ = 0 := by
    unfold clamped_ratio_minus_correction
    apply max_eq_right
    have h1 : 4 * (B : ℝ) / 3 ≤ 4 * B * μ / four_times_b_plus_one B₁ := by
      rw [le_div_iff₀ hm]
      have : (0 : ℝ) ≤ 4 * B := by positivity
      nlinarith
    have h2 : ratio_b_plus_five B ≤ 4 * (B : ℝ) / 3 := by
      unfold ratio_b_plus_five
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [hγ, nonpos_gamma_zero le_rfl (inverse_two_b_plus_two_pos B).le]
  simp

theorem vanishes_large_index_depth_threshold_counting {B₁ : ℕ} {μ : ℝ} (hμ : 0 < μ) {i : ℕ}
    (hi : (four_times_b_plus_one B₁ : ℝ) / 8 + 2 ≤ i) : weighted_log_sum_definition B₁ μ i = 0 := by
  unfold weighted_log_sum_definition
  apply Finset.sum_eq_zero
  intro B hB
  have etale_lifting_3 : (2 : ℝ) ≤ B := by exact_mod_cast (Finset.mem_Icc.mp hB).1
  have h_lin_form_bound : (B : ℝ) ≤ B₁ := by exact_mod_cast (Finset.mem_Icc.mp hB).2
  have hm := N_is_positive B₁
  have he := inverse_two_b_plus_two_pos B
  have h_diag_bound_2 : 0 ≤ clamped_ratio_minus_correction B₁ B μ := le_max_right _ _
  have hτ := ratio_b_plus_five_pos B
  have hden_2 : clamped_ratio_minus_correction B₁ B μ < ratio_b_plus_five B := by
    unfold clamped_ratio_minus_correction
    have : 0 < 4 * (B : ℝ) * μ / four_times_b_plus_one B₁ := by positivity
    exact max_lt (by linarith) hτ
  have e_ge_four : clamped_ratio_minus_correction B₁ B μ / (4 * inverse_two_b_plus_two B) = clamped_ratio_minus_correction B₁ B μ * ((B : ℝ) + 1) / 2 := by
    unfold inverse_two_b_plus_two
    field_simp
    ring
  have h_left_kernel : ratio_b_plus_five B * ((B : ℝ) + 1) = B + 5 := by
    unfold ratio_b_plus_five
    field_simp
  have hx : clamped_ratio_minus_correction B₁ B μ / (4 * inverse_two_b_plus_two B) + 1 / 2 < ((i + 1 : ℕ) : ℝ) := by
    rw [e_ge_four]
    push_cast
    rw [four_times_b_plus_one_cast] at hi
    have : clamped_ratio_minus_correction B₁ B μ * ((B : ℝ) + 1) < B + 5 := by
      rw [← h_left_kernel]
      exact mul_lt_mul_of_pos_right hden_2 (by positivity)
    linarith
  have hfix : rounded_gamma_over_4e (clamped_ratio_minus_correction B₁ B μ) (inverse_two_b_plus_two B) ≤ i := by
    unfold rounded_gamma_over_4e
    have := (Nat.floor_lt (by positivity)).mpr hx
    omega
  rw [vanishes_depth_threshold_counting h_diag_bound_2 he _ hfix]
  simp

end additive_combinatorics_sieve.CoefficientData
