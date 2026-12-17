import Proofs.hyperelliptic_transcendental

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace mordell_duplication_iteration

def ratio_mod_p (u v : ℚ) : ℚ := 3 * u ^ 2 / (2 * v)

def double_indices (p : ℚ × ℚ) : ℚ × ℚ :=
  (ratio_mod_p p.1 p.2 ^ 2 - 2 * p.1, ratio_mod_p p.1 p.2 * (p.1 - (ratio_mod_p p.1 p.2 ^ 2 - 2 * p.1)) - p.2)

def scaled_y0 : ℕ → ℚ × ℚ
  | 0 => (129 / 100, -383 / 1000)
  | k + 1 => double_indices (scaled_y0 k)

lemma tangent_slope_cleared {u v : ℚ} (frame_derivative_formula : v ≠ 0) : ratio_mod_p u v * (2 * v) = 3 * u ^ 2 := by
  unfold ratio_mod_p; field_simp

lemma duplication_preserves_curve {u v : ℚ} (frame_derivative_formula : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) :
    (double_indices (u, v)).2 ^ 2 = (double_indices (u, v)).1 ^ 3 - 2 := by
  have h2 := tangent_slope_cleared (u := u) frame_derivative_formula
  simp only [double_indices]
  linear_combination h + (ratio_mod_p u v ^ 2 - 3 * u) * h2

lemma duplication_first_coord {u v : ℚ} (frame_derivative_formula : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) :
    (double_indices (u, v)).1 = (u ^ 4 + 16 * u) / (4 * v ^ 2) := by
  have h2 := tangent_slope_cleared (u := u) frame_derivative_formula
  simp only [double_indices]
  rw [eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 frame_derivative_formula))]
  linear_combination (2 * ratio_mod_p u v * v + 3 * u ^ 2) * h2 - 8 * u * h

lemma padic_val_two_of_two : padicValRat 2 (2 : ℚ) = 1 := by
  simpa using padicValRat.self (p := 2) (by norm_num)

lemma padic_val_two_pow (k : ℕ) : padicValRat 2 ((2 : ℚ) ^ k) = k := by
  rw [padicValRat.pow, padic_val_two_of_two, mul_one]

lemma padic_val_two_odd (n : ℕ) (hn : ¬ 2 ∣ n) : padicValRat 2 (n : ℚ) = 0 := by
  rw [← padicValRat_of_nat, padicValNat.eq_zero_of_not_dvd hn, Nat.cast_zero]

lemma val_add_height_bound_valuation_framework {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) (h : padicValRat 2 q < padicValRat 2 r) :
    q + r ≠ 0 ∧ padicValRat 2 (q + r) = padicValRat 2 q := by
  have hs : q + r ≠ 0 := by
    intro h0
    have e : r = -q := by linear_combination h0
    rw [e, padicValRat.neg] at h
    exact lt_irrefl _ h
  exact ⟨hs, padicValRat.add_eq_of_lt hs hq hr h⟩

lemma duplication_val_decreases {u v : ℚ} (frame_derivative_formula : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) {n : ℤ} (hn : n < 0)
    (hu : padicValRat 2 u = n) : padicValRat 2 (double_indices (u, v)).1 = n - 2 := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp at hu
    omega
  have h_smul_four_a : (16 : ℚ) = 2 ^ 4 := by norm_num
  have eval_one_plus_three_sum_twelve : (4 : ℚ) = 2 ^ 2 := by norm_num
  have global_presentation_existence_conjecture_trivial : padicValRat 2 (v ^ 2) = 3 * n := by
    have a := val_add_height_bound_valuation_framework (q := u ^ 3) (r := -2) (pow_ne_zero 3 u0) (by norm_num)
      (by rw [padicValRat.pow, hu, padicValRat.neg, padic_val_two_of_two]; push_cast; omega)
    rw [h, sub_eq_add_neg, a.2, padicValRat.pow, hu]
    push_cast; ring
  have hs := val_add_height_bound_valuation_framework (q := u ^ 4) (r := 16 * u) (pow_ne_zero 4 u0) (mul_ne_zero (by norm_num) u0)
    (by rw [padicValRat.pow, padicValRat.mul (by norm_num) u0, hu, h_smul_four_a, padic_val_two_pow]
        push_cast; omega)
  rw [duplication_first_coord frame_derivative_formula h, padicValRat.div hs.1 (mul_ne_zero (by norm_num) (pow_ne_zero 2 frame_derivative_formula)), hs.2,
    padicValRat.mul (by norm_num) (pow_ne_zero 2 frame_derivative_formula), global_presentation_existence_conjecture_trivial, padicValRat.pow, hu, eval_one_plus_three_sum_twelve, padic_val_two_pow]
  push_cast; ring

lemma duplication_second_coord_nonzero {u v : ℚ} (frame_derivative_formula : v ≠ 0) (h : v ^ 2 = u ^ 3 - 2) {n : ℤ} (hn : n < 0)
    (hu : padicValRat 2 u = n) : (double_indices (u, v)).2 ≠ 0 := by
  intro h0
  have hc := duplication_preserves_curve frame_derivative_formula h
  rw [h0] at hc
  have h3 : (double_indices (u, v)).1 ^ 3 = 2 := by linear_combination -hc
  have := congrArg (padicValRat 2) h3
  rw [padicValRat.pow, duplication_val_decreases frame_derivative_formula h hn hu, padic_val_two_of_two] at this
  push_cast at this
  omega

lemma duplication_iterate_properties (k : ℕ) : (scaled_y0 k).2 ≠ 0 ∧ (scaled_y0 k).2 ^ 2 = (scaled_y0 k).1 ^ 3 - 2 ∧
    padicValRat 2 (scaled_y0 k).1 = -2 - 2 * k := by
  induction k with
  | zero =>
    refine ⟨by norm_num [scaled_y0], by norm_num [scaled_y0], ?_⟩
    have e : (scaled_y0 0).1 = ((129 : ℕ) : ℚ) / ((25 : ℕ) : ℚ) / 2 ^ 2 := by norm_num [scaled_y0]
    rw [e, padicValRat.div (by norm_num) (by norm_num), padicValRat.div (by norm_num) (by norm_num),
      padic_val_two_odd 129 (by norm_num), padic_val_two_odd 25 (by norm_num), padic_val_two_pow]
    norm_num
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hn : (-2 - 2 * (k : ℤ)) < 0 := by omega
    have e : scaled_y0 (k + 1) = double_indices ((scaled_y0 k).1, (scaled_y0 k).2) := rfl
    rw [e]
    refine ⟨duplication_second_coord_nonzero h1 h2 hn h3, duplication_preserves_curve h1 h2, ?_⟩
    rw [duplication_val_decreases h1 h2 hn h3]
    push_cast; ring

lemma denominator_lower_bound_mordell_duplication_iteration {q : ℚ} {m : ℕ} (h : padicValRat 2 q = -(m : ℤ)) : 2 ^ m ≤ q.den := by
  have hd : padicValRat 2 q = padicValInt 2 q.num - padicValNat 2 q.den := rfl
  have hm : m ≤ padicValNat 2 q.den := by
    have : (0 : ℤ) ≤ padicValInt 2 q.num := Nat.cast_nonneg _
    omega
  exact (Nat.pow_le_pow_right (by norm_num) hm).trans (Nat.le_of_dvd q.den_pos pow_padicValNat_dvd)

lemma log_den_le_log_height (q : ℚ) : Real.log q.den ≤ logHeight₁ q := by
  rw [Rat.logHeight₁_eq_log_max]
  exact Real.log_le_log (by exact_mod_cast q.den_pos) (by exact_mod_cast le_max_right _ _)

lemma mordell_eq_implies_square_denominator {u v : ℚ} (h : v ^ 2 = u ^ 3 - 2) : IsSquare u.den := by
  have e : v.den ^ 2 = u.den ^ 3 := by
    have := congrArg Rat.den h
    rwa [Rat.den_pow, Rat.sub_ofNat_den, Rat.den_pow] at this
  have hd : u.den ∣ v.den := by
    rw [← Nat.pow_dvd_pow_iff two_ne_zero, e]
    exact Dvd.intro u.den (by ring)
  obtain ⟨r, hr⟩ := hd
  refine ⟨r, ?_⟩
  have hpos := u.den_pos
  have : u.den ^ 2 * u.den = u.den ^ 2 * (r * r) := by
    calc u.den ^ 2 * u.den = u.den ^ 3 := by ring
      _ = (u.den * r) ^ 2 := by rw [← hr, e]
      _ = u.den ^ 2 * (r * r) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by positivity) this

lemma unbounded_mordell_solutions (M : ℝ) : ∃ u v : ℚ, v ≠ 0 ∧ v ^ 2 = u ^ 3 - 2 ∧ IsSquare u.den ∧
    M ≤ logHeight₁ u := by
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_ge (M / Real.log 2)
  obtain ⟨h1, h2, h3⟩ := duplication_iterate_properties k
  refine ⟨_, _, h1, h2, mordell_eq_implies_square_denominator h2, ?_⟩
  have hm : padicValRat 2 (scaled_y0 k).1 = -((2 * k + 2 : ℕ) : ℤ) := by rw [h3]; push_cast; ring
  have hd := denominator_lower_bound_mordell_duplication_iteration hm
  calc M ≤ k * Real.log 2 := by rwa [div_le_iff₀ linear_le_tower] at hk
    _ ≤ ((2 * k + 2 : ℕ) : ℝ) * Real.log 2 := by
        gcongr
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    _ = Real.log ((2 : ℝ) ^ (2 * k + 2)) := by rw [Real.log_pow]
    _ ≤ Real.log ((scaled_y0 k).1.den) := Real.log_le_log (by positivity) (by exact_mod_cast hd)
    _ ≤ _ := log_den_le_log_height _

lemma aeval_identity_mordell {u : ℚ} (hu : u ≠ 3) :
    aeval ((u - 3)⁻¹ - 1) specific_quartic_polynomial * (u - 3) ^ 4 = u ^ 3 - 2 := by
  have hs : u - 3 ≠ 0 := sub_ne_zero.mpr hu
  simp only [specific_quartic_polynomial, map_add, map_mul, map_pow, aeval_X, map_ofNat]
  field_simp
  ring

end mordell_duplication_iteration

theorem mordell_duplication_iteration : unbounded_height_cubic := by
  intro M
  refine ⟨mordell_duplication_iteration.unbounded_mordell_solutions M, ?_⟩
  set T : ℝ := (totalWeight ℚ : ℝ) * Real.log 2 with hT
  have valuation_subring_integral_2 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  obtain ⟨u, v, frame_derivative_formula, h, -, hM⟩ :=
    mordell_duplication_iteration.unbounded_mordell_solutions (max M 0 + 2 * T + logHeight₁ (3 : ℚ) + 1)
  have hu : u ≠ 3 := by
    rintro rfl
    linarith [le_max_right M 0]
  have hs : u - 3 ≠ 0 := sub_ne_zero.mpr hu
  refine ⟨(u - 3)⁻¹ - 1, v / (u - 3) ^ 2, div_ne_zero frame_derivative_formula (pow_ne_zero 2 hs), ?_, ?_⟩
  · have key := mordell_duplication_iteration.aeval_identity_mordell hu
    rw [div_pow, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hs)), h, ← key]
    ring
  · have a1 := logHeight₁_add_le (u - 3) (3 : ℚ)
    have a2 := logHeight₁_add_le ((u - 3)⁻¹ - 1) (1 : ℚ)
    rw [sub_add_cancel] at a1 a2
    rw [logHeight₁_inv, logHeight₁_one] at a2
    linarith [le_max_left M 0]

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
