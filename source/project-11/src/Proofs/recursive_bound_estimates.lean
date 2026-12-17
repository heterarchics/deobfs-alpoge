import Proofs.lattice_interpolation_height

section

noncomputable section
namespace multivariate_polynomial_homogeneous.tower_double_exp_bound

theorem nonneg_recursive_bound_estimates_2 (k s j : ℕ) : 0 ≤ geometric_term k s j := by
  unfold geometric_term k_sq_plus_k_recursive_bound_estimates inv_twelve_k_sq
  split_ifs <;> positivity

private theorem closed_form_recursive_bound_estimates {k s j : ℕ} (hj : j ≠ 0) :
    geometric_term k s j = 1 / (4 * k_sq_plus_k_recursive_bound_estimates k) * (inv_twelve_k_sq k / (k : ℝ) ^ 2) ^ (s - j) := by
  simp only [geometric_term, hj, ↓reduceIte]

theorem nonneg_recursive_bound_estimates_3 (k : ℕ) : 0 ≤ inv_twelve_k_sq k := by
  unfold inv_twelve_k_sq; positivity

theorem pos_recursive_bound_estimates_2 {k : ℕ} (hk : 1 ≤ k) : 0 < inv_twelve_k_sq k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold inv_twelve_k_sq; positivity

section entropy_method_data
variable {ι κ φ : Type} {n s k : ℕ}

theorem color_assignment_bounded_by_n (hn : 0 < n) (l : entropy_method_data ι κ φ s) : color_assignment ι κ φ n s l ≤ n := by
  unfold color_assignment; split <;> omega

end entropy_method_data

section hypotheses_bundle_dual_number_product_coefficients
variable {k s : ℕ} (hk : 1 ≤ k)
include hk

theorem pos_recursive_bound_estimates_3 : 0 < k_sq_plus_k_recursive_bound_estimates k := by
  have : (0 : ℝ) < k := Nat.cast_pos.2 hk
  unfold k_sq_plus_k_recursive_bound_estimates; positivity

theorem ratio_bounds_recursive_bound_estimates :
    0 < inv_twelve_k_sq k / (k : ℝ) ^ 2 ∧ inv_twelve_k_sq k / (k : ℝ) ^ 2 ≤ 1 / 12 := by
  have h : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hk)
  unfold inv_twelve_k_sq
  refine ⟨by positivity, ?_⟩
  rw [div_div]
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

theorem succ_pos_recursive_bound_estimates (j : ℕ) : 0 < geometric_term k s (j + 1) := by
  have := pos_recursive_bound_estimates_3 hk
  have := (ratio_bounds_recursive_bound_estimates hk).1
  rw [closed_form_recursive_bound_estimates j.succ_ne_zero]
  positivity

theorem growth_factor_recursive_bound_estimates {j : ℕ} (hj : j < s) : 12 * geometric_term k s j ≤ geometric_term k s (j + 1) := by
  rcases j with _ | j
  · simpa [geometric_term] using (succ_pos_recursive_bound_estimates (s := s) hk 0).le
  have e : geometric_term k s (j + 1) =
      geometric_term k s (j + 1 + 1) * (inv_twelve_k_sq k / (k : ℝ) ^ 2) := by
    rw [closed_form_recursive_bound_estimates j.succ_ne_zero, closed_form_recursive_bound_estimates (j + 1).succ_ne_zero,
      show s - (j + 1) = s - (j + 1 + 1) + 1 by omega, pow_succ, mul_assoc]
  have := mul_le_mul_of_nonneg_left (ratio_bounds_recursive_bound_estimates hk).2
    (succ_pos_recursive_bound_estimates (s := s) hk (j + 1)).le
  linarith

theorem partial_sum_bound_recursive_bound_estimates_3 {j : ℕ} (hj : j ≤ s) :
    ∑ i ∈ Finset.range j, geometric_term k s (i + 1) ≤ 2 * geometric_term k s j := by
  induction j with
  | zero => simp [geometric_term]
  | succ j ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), growth_factor_recursive_bound_estimates hk (show j < s by omega), nonneg_recursive_bound_estimates_2 k s j]

theorem times_bound (j : ℕ) : k_sq_plus_k_recursive_bound_estimates k * geometric_term k s j ≤ 1 / 4 := by
  have hq := pos_recursive_bound_estimates_3 hk
  obtain ⟨h0, h12⟩ := ratio_bounds_recursive_bound_estimates hk
  rw [geometric_term]
  split_ifs
  · norm_num
  · have h1 : (inv_twelve_k_sq k / (k : ℝ) ^ 2) ^ (s - j) ≤ 1 := pow_le_one₀ h0.le (by linarith)
    have e : k_sq_plus_k_recursive_bound_estimates k / (4 * k_sq_plus_k_recursive_bound_estimates k) = 1 / 4 := by field_simp
    rw [← mul_assoc, mul_one_div, e]
    linarith

theorem formula_recursive_bound_estimates : base_weight k s = geometric_term k s 1 * (inv_twelve_k_sq k / (k : ℝ) ^ 2) / 20 := by
  rw [base_weight]; ring

theorem pos_recursive_bound_estimates_4 : 0 < base_weight k s := by
  have := succ_pos_recursive_bound_estimates (s := s) hk 0
  have := (ratio_bounds_recursive_bound_estimates hk).1
  rw [formula_recursive_bound_estimates hk]; positivity

theorem lower_bound_on_sequence_term {j : ℕ} (hj : j < s) :
    240 * base_weight k s ≤ geometric_term k s (j + 1) := by
  induction j with
  | zero =>
    have := mul_le_mul_of_nonneg_left (ratio_bounds_recursive_bound_estimates hk).2
      (succ_pos_recursive_bound_estimates (s := s) hk 0).le
    rw [formula_recursive_bound_estimates hk]
    linarith
  | succ j ih =>
    linarith [ih (by omega), growth_factor_recursive_bound_estimates hk hj, succ_pos_recursive_bound_estimates (s := s) hk j]

omit hk in
theorem recurrence_relation {j : ℕ} (hj : j < s) :
    partial_sum_bound_recursive_bound_estimates_2 k s j = partial_sum_bound_recursive_bound_estimates_2 k s (j + 1) + k_sq_plus_k_recursive_bound_estimates k * geometric_term k s (j + 1) := by
  have e : Finset.Ioc j s = insert (j + 1) (Finset.Ioc (j + 1) s) := by
    ext i; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [partial_sum_bound_recursive_bound_estimates_2, partial_sum_bound_recursive_bound_estimates_2, e, Finset.sum_insert (by simp)]
  ring

theorem monotone_decreasing_recursive_bound_estimates {i j : ℕ} (h : i ≤ j) (hj : j ≤ s) : partial_sum_bound_recursive_bound_estimates_2 k s j ≤ partial_sum_bound_recursive_bound_estimates_2 k s i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have := recurrence_relation (k := k) (show j < s by omega)
    have := mul_pos (pos_recursive_bound_estimates_3 hk) (succ_pos_recursive_bound_estimates (s := s) hk j)
    linarith [ih (by omega)]

theorem upper_bound_two_thirds_recursive_bound_estimates (hs : 0 < s) {j : ℕ} (hj : j ≤ s) : partial_sum_bound_recursive_bound_estimates_2 k s j ≤ 2 / 3 := by
  refine (monotone_decreasing_recursive_bound_estimates hk j.zero_le hj).trans ?_
  have e : ∑ i ∈ Finset.Ioc 0 s, geometric_term k s i =
      ∑ i ∈ Finset.range s, geometric_term k s (i + 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (geometric_term k s) 0 s 1]
    rfl
  have h1 := mul_le_mul_of_nonneg_left (partial_sum_bound_recursive_bound_estimates_3 (s := s) hk le_rfl) (pos_recursive_bound_estimates_3 hk).le
  have h5 : 1 ≤ k_sq_plus_k_recursive_bound_estimates k := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
    unfold k_sq_plus_k_recursive_bound_estimates; nlinarith
  have reduction_coordinate_height_dichotomy := le_mul_of_one_le_left (succ_pos_recursive_bound_estimates (s := s) hk 0).le h5
  rw [partial_sum_bound_recursive_bound_estimates_2, e]
  linarith [times_bound (s := s) hk s, times_bound (s := s) hk 1,
    lower_bound_on_sequence_term hk hs]

theorem strict_decreasing_with_offset {i j : ℕ} (h : i < j) (hj : j ≤ s) :
    scaled_weight_recursive_bound_estimates k s j + 2 * base_weight k s ≤ scaled_weight_recursive_bound_estimates k s i := by
  have h1 : ((s - j : ℕ) : ℝ) + 1 ≤ (s - i : ℕ) := by
    exact_mod_cast (show s - j + 1 ≤ s - i by omega)
  have := mul_le_mul_of_nonneg_right h1 (pos_recursive_bound_estimates_4 (s := s) hk).le
  unfold scaled_weight_recursive_bound_estimates
  linarith

end hypotheses_bundle_dual_number_product_coefficients

end multivariate_polynomial_homogeneous.tower_double_exp_bound
