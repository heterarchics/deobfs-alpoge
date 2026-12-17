import Proofs.truncated_valuation_sum

noncomputable section

open PowerSeries Finset

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.root_log_height_bound

open truncated_valuation_estimates

variable {R : Type} [CommRing R] {ν : RingSeminorm R} {r : ℝ}

private theorem valuation_of_zero_power_series (N : ℕ) : truncated_valuation_weighted_sum ν r N (0 : PowerSeries R) = 0 := by
  simp [truncated_valuation_weighted_sum]

private theorem valuation_mul_bound_power_series_valuation_bounds (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) :
    truncated_valuation_weighted_sum ν r (N + 1) (p * q) ≤ truncated_valuation_weighted_sum ν r N p * truncated_valuation_weighted_sum ν r N q := by
  obtain ⟨p', rfl⟩ := X_dvd_iff.mpr hp
  obtain ⟨q', rfl⟩ := X_dvd_iff.mpr hq
  rw [show X * p' * (X * q') = X * (X * (p' * q')) by ring, trunc_X_mul_succ]
  cases N with
  | zero =>
    have h0 : ∀ s : PowerSeries R, truncated_valuation_weighted_sum ν r 0 (X * s) = 0 := fun s => by
      simp [truncated_valuation_weighted_sum, coeff_zero_X_mul]
    rw [h0, h0]; simp
  | succ N =>
    rw [trunc_X_mul_succ, trunc_X_mul_succ, trunc_X_mul_succ]
    calc r * (r * truncated_valuation_weighted_sum ν r N (p' * q'))
        ≤ r * (r * (truncated_valuation_weighted_sum ν r N p' * truncated_valuation_weighted_sum ν r N q')) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (trunc_mul_le (ν := ν) hr N p' q') hr) hr
      _ = r * truncated_valuation_weighted_sum ν r N p' * (r * truncated_valuation_weighted_sum ν r N q') := by ring

private theorem valuation_mul_minus_one_bound (hr : 0 ≤ r) (N : ℕ) {p q : PowerSeries R} {x y : ℝ}
    (hp : truncated_valuation_weighted_sum ν r N (p - 1) ≤ x) (hq : truncated_valuation_weighted_sum ν r N (q - 1) ≤ y) :
    truncated_valuation_weighted_sum ν r N (p * q - 1) ≤ (1 + x) * (1 + y) - 1 := by
  have h0p := truncated_valuation_sum_nonneg (ν := ν) hr N (p - 1)
  have h0q := truncated_valuation_sum_nonneg (ν := ν) hr N (q - 1)
  have e : p * q - 1 = (p - 1) * (q - 1) + (p - 1) + (q - 1) := by ring
  have h1 := truncated_sum_subadditive (ν := ν) hr N ((p - 1) * (q - 1) + (p - 1)) (q - 1)
  have h2 := truncated_sum_subadditive (ν := ν) hr N ((p - 1) * (q - 1)) (p - 1)
  have h3 := trunc_mul_le (ν := ν) hr N (p - 1) (q - 1)
  have hx : 0 ≤ x := h0p.trans hp
  have h4 := mul_le_mul hp hq h0q hx
  rw [e]
  linarith

private theorem valuation_pow_minus_one_bound_power_series_valuation_bounds (hr : 0 ≤ r) (N : ℕ) {p : PowerSeries R} {x : ℝ}
    (hp : truncated_valuation_weighted_sum ν r N (p - 1) ≤ x) (n : ℕ) : truncated_valuation_weighted_sum ν r N (p ^ n - 1) ≤ (1 + x) ^ n - 1 := by
  induction n with
  | zero => simp [valuation_of_zero_power_series]
  | succ n ih =>
    rw [pow_succ]
    have := valuation_mul_minus_one_bound (ν := ν) hr N ih hp
    calc truncated_valuation_weighted_sum ν r N (p ^ n * p - 1) ≤ (1 + ((1 + x) ^ n - 1)) * (1 + x) - 1 := this
      _ = (1 + x) ^ (n + 1) - 1 := by ring

private theorem one_plus_power_le_next_power {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (hn : 2 * n * x ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have h1 : 2 * n * x ≤ 1 := by nlinarith
    have := ih h1
    rw [pow_succ]
    nlinarith

private theorem geometric_sum_bound_weighted_sum_bounds_3_2 {q : ℝ} (zero_character_bounded_denominator : 0 ≤ q) (hq : q ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q := by
  have key : ∀ n : ℕ, ∑ k ∈ range n, q ^ (k + 1) ≤ 2 * q - 2 * q ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 : 0 ≤ q ^ (n + 1) := pow_nonneg zero_character_bounded_denominator _
      have h2 : q ^ (n + 1 + 1) = q * q ^ (n + 1) := by ring
      nlinarith
  have := key n
  have : 0 ≤ q ^ (n + 1) := pow_nonneg zero_character_bounded_denominator _
  linarith

private theorem coeff_pow_X_mul_eq_zero (W : PowerSeries R) {m k : ℕ} (h : m < k) : coeff m ((X * W) ^ k) = 0 := by
  rw [mul_pow, coeff_X_pow_mul']
  split_ifs with h'
  · omega
  · rfl

theorem seminorm_power_series_approximation_bound (ν : RingSeminorm R) (hν : ν 1 ≤ 1) {a : ℕ} (ha : 0 < a) {t : R}
    (hat : (a : R) * t = 1) {T M B : ℝ} (hT : ν t ≤ T) (analytic_approx : 1 ≤ T) (hM : 1 ≤ M) (hB : 1 ≤ B)
    {W E : PowerSeries R} (hW : constantCoeff W = 1) (hE : ∀ k, ν (coeff k E) ≤ M * B ^ k)
    (heq : ∀ n, coeff n (W ^ a) = coeff n (∑ k ∈ range (n + 1), C (coeff k E) * (X * W) ^ k)) (N : ℕ) :
    truncated_valuation_weighted_sum ν (1 / (32 * a ^ 2 * T ^ 2 * M * B)) N (W - 1) ≤ 1 / 2 := by
  have imaginary_part_inequality : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have valuation_subring_integral_2 : 0 < T := by linarith
  have omega1_relation : 0 < M := by linarith
  have hB0 : 0 < B := by linarith
  have H_product_rule : (1 : ℝ) ≤ a ^ 2 * T ^ 2 * M :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ imaginary_part_inequality) (one_le_pow₀ analytic_approx)) hM
  obtain ⟨r, h_r_def⟩ : ∃ r : ℝ, r = 1 / (32 * a ^ 2 * T ^ 2 * M * B) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [h_r_def]; positivity
  obtain ⟨η, eta_def⟩ : ∃ η : ℝ, η = 1 / (4 * a ^ 2 * T) := ⟨_, rfl⟩
  have h_cc_nonzero : 0 < η := by rw [eta_def]; positivity
  have h_26 : (1 : ℝ) ≤ a * T := one_le_mul_of_one_le_of_one_le imaginary_part_inequality analytic_approx
  have h_lift_solution : η ≤ 1 / 2 := by
    rw [eta_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h_c_plus_one_le : 2 * a * η ≤ 1 := by
    rw [eta_def, mul_one_div, div_le_one (by positivity)]
    nlinarith
  have h_bound_product_2 : 2 * B * r ≤ 1 / 2 := by
    rw [h_r_def, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨x, h_def_x⟩ : ∃ x, x = W - 1 := ⟨_, rfl⟩
  have hx0 : constantCoeff x = 0 := by rw [h_def_x]; simp [hW]
  have he0 : coeff 0 E = 1 := by
    have h := heq 0
    rw [sum_range_one, pow_zero, mul_one, coeff_zero_C, coeff_zero_eq_constantCoeff_apply, map_pow, hW,
      one_pow] at h
    exact h.symm
  obtain ⟨S, h_s_def_2⟩ : ∃ S, S = ∑ j ∈ range a, (W ^ j - 1) := ⟨_, rfl⟩
  have hS0 : constantCoeff S = 0 := by rw [h_s_def_2]; simp [hW]
  have fiber_product_construction : C (a : R) * x = (W ^ a - 1) - x * S := by
    rw [← geom_sum_mul W a, h_s_def_2, sum_sub_distrib, sum_const, card_range, h_def_x, map_natCast, nsmul_eq_mul,
      mul_one]
    ring
  have hsum : ∀ m n', m ≤ n' → coeff m (∑ k ∈ range n', C (coeff (k + 1) E) * (X * W) ^ (k + 1)) =
      coeff m (∑ k ∈ range m, C (coeff (k + 1) E) * (X * W) ^ (k + 1)) := by
    intro m n' hn'
    rw [map_sum, map_sum]
    symm
    apply sum_subset (range_subset_range.mpr hn')
    intro k _ hk'
    rw [coeff_C_mul, coeff_pow_X_mul_eq_zero W (by simp at hk'; omega), mul_zero]
  have coeff_formula : ∀ n, ∀ m ≤ n + 1, coeff m x =
      coeff m (C t * (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S)) := by
    intro n m hm
    have hG : coeff m (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) = coeff m (W ^ a - 1) := by
      rw [hsum m (n + 1) hm, map_sub, heq m, sum_range_succ', pow_zero, mul_one, he0, map_one, map_add, add_sub_cancel_right]
    have fiber_product_exists := congrArg (coeff m) fiber_product_construction
    rw [coeff_C_mul, map_sub] at fiber_product_exists
    rw [coeff_C_mul, map_sub, hG, ← fiber_product_exists, ← mul_assoc, mul_comm t, hat, one_mul]
  have key : ∀ n, truncated_valuation_weighted_sum ν r n x ≤ η := by
    intro n
    induction n with
    | zero =>
      rw [truncated_valuation_weighted_sum, sum_range_one, pow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, hx0, map_zero]
      exact h_cc_nonzero.le
    | succ n ih =>
      have h_w_none_eq : truncated_valuation_weighted_sum ν r n W ≤ 2 := by
        have h1 := truncated_sum_subadditive (ν := ν) hr0.le n 1 x
        rw [show (1 : PowerSeries R) + x = W by rw [h_def_x]; ring] at h1
        have h2 := trunc_one_le_one (ν := ν) (r := r) hν n
        linarith
      have hSn : truncated_valuation_weighted_sum ν r n S ≤ 1 / (2 * T) := by
        have h1 := trunc_finset_sum_le (ν := ν) hr0.le n (range a) (fun j => W ^ j - 1)
        have h2 : ∀ j ∈ range a, truncated_valuation_weighted_sum ν r n (W ^ j - 1) ≤ 2 * a * η := by
          intro j hj
          have h3 := valuation_pow_minus_one_bound_power_series_valuation_bounds (ν := ν) hr0.le n (p := W) (x := η) (by rw [← h_def_x]; exact ih) j
          have house_pow_le_pow_house : (1 + η) ^ j ≤ (1 + η) ^ a := pow_le_pow_right₀ (by linarith) (mem_range.mp hj).le
          have hb := one_plus_power_le_next_power h_cc_nonzero.le a h_c_plus_one_le
          linarith
        calc truncated_valuation_weighted_sum ν r n S ≤ ∑ j ∈ range a, truncated_valuation_weighted_sum ν r n (W ^ j - 1) := by rw [h_s_def_2]; exact h1
          _ ≤ ∑ j ∈ range a, 2 * a * η := sum_le_sum h2
          _ = a * (2 * a * η) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ = 1 / (2 * T) := by rw [eta_def]; field_simp; ring
      have hxS : truncated_valuation_weighted_sum ν r (n + 1) (x * S) ≤ η * (1 / (2 * T)) :=
        (valuation_mul_bound_power_series_valuation_bounds (ν := ν) hr0.le n hx0 hS0).trans
          (mul_le_mul ih hSn (truncated_valuation_sum_nonneg (ν := ν) hr0.le n S) h_cc_nonzero.le)
      have h_gap_strict : truncated_valuation_weighted_sum ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) ≤
          4 * M * B * r := by
        calc _ ≤ ∑ k ∈ range (n + 1), truncated_valuation_weighted_sum ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1)) :=
              trunc_finset_sum_le (ν := ν) hr0.le _ _ _
          _ ≤ ∑ k ∈ range (n + 1), M * (2 * B * r) ^ (k + 1) := by
              apply sum_le_sum
              intro k _
              have h1 := trunc_const_mul_le (ν := ν) hr0.le (n + 1) (coeff (k + 1) E) ((X * W) ^ (k + 1))
              have h2 := trunc_X_pow_mul_succ_le (ν := ν) hr0.le n (j := k + 1) (by omega) (W ^ (k + 1))
              rw [← mul_pow] at h2
              have h3 := trunc_pow_le (ν := ν) hν hr0.le n (k + 1) W
              have h4 : truncated_valuation_weighted_sum ν r n W ^ (k + 1) ≤ 2 ^ (k + 1) :=
                pow_le_pow_left₀ (truncated_valuation_sum_nonneg (ν := ν) hr0.le n W) h_w_none_eq _
              have reduction_coordinate_height_dichotomy : 0 ≤ truncated_valuation_weighted_sum ν r (n + 1) ((X * W) ^ (k + 1)) := truncated_valuation_sum_nonneg (ν := ν) hr0.le _ _
              calc truncated_valuation_weighted_sum ν r (n + 1) (C (coeff (k + 1) E) * (X * W) ^ (k + 1))
                  ≤ ν (coeff (k + 1) E) * truncated_valuation_weighted_sum ν r (n + 1) ((X * W) ^ (k + 1)) := h1
                _ ≤ (M * B ^ (k + 1)) * (r ^ (k + 1) * 2 ^ (k + 1)) :=
                    mul_le_mul (hE (k + 1))
                      (h2.trans (mul_le_mul_of_nonneg_left (h3.trans h4) (pow_nonneg hr0.le _))) reduction_coordinate_height_dichotomy
                      (by positivity)
                _ = M * (2 * B * r) ^ (k + 1) := by ring
          _ = M * ∑ k ∈ range (n + 1), (2 * B * r) ^ (k + 1) := by rw [mul_sum]
          _ ≤ M * (2 * (2 * B * r)) :=
              mul_le_mul_of_nonneg_left (geometric_sum_bound_weighted_sum_bounds_3_2 (by positivity) h_bound_product_2 _) omega1_relation.le
          _ = 4 * M * B * r := by ring
      have reduce_polynomial_identity_to_S : truncated_valuation_weighted_sum ν r (n + 1) x ≤ T * (4 * M * B * r + η * (1 / (2 * T))) := by
        rw [trunc_congr (ν := ν) (coeff_formula n)]
        calc _ ≤ ν t * truncated_valuation_weighted_sum ν r (n + 1)
                (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1) - x * S) :=
              trunc_const_mul_le (ν := ν) hr0.le _ _ _
          _ ≤ T * (truncated_valuation_weighted_sum ν r (n + 1) (∑ k ∈ range (n + 1), C (coeff (k + 1) E) * (X * W) ^ (k + 1)) +
                truncated_valuation_weighted_sum ν r (n + 1) (x * S)) :=
              mul_le_mul hT (trunc_sub_le_add (ν := ν) hr0.le _ _ _) (truncated_valuation_sum_nonneg (ν := ν) hr0.le _ _) valuation_subring_integral_2.le
          _ ≤ T * (4 * M * B * r + η * (1 / (2 * T))) :=
              mul_le_mul_of_nonneg_left (add_le_add h_gap_strict hxS) valuation_subring_integral_2.le
      have complex_sign_to_zmod2 : T * (4 * M * B * r + η * (1 / (2 * T))) = η := by
        rw [h_r_def, eta_def]; field_simp; ring
      linarith
  rw [← h_r_def, ← h_def_x]
  exact (key N).trans h_lift_solution

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds.root_log_height_bound
