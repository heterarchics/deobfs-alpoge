module
public import Proofs.iterate_depth_threshold

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.CoefficientData

open additive_combinatorics_sieve.iterate_step_gap_bounds

def rounded_gamma_over_4e (γ e : ℝ) : ℕ := ⌊γ / (4 * e) + 1 / 2⌋₊

def fractional_part_gamma_over_4e (γ e : ℝ) : ℝ := Int.fract (γ / (4 * e) + 1 / 2)

def quadratic_penalty (e : ℝ) (b i : ℕ) : ℝ := 2 * e * (max ((b : ℝ) - (i + 1)) 0) ^ 2

def linear_interpolation_of_penalty (γ e : ℝ) (i : ℕ) : ℝ :=
  (1 - fractional_part_gamma_over_4e γ e) * quadratic_penalty e (rounded_gamma_over_4e γ e) i + fractional_part_gamma_over_4e γ e * quadratic_penalty e (rounded_gamma_over_4e γ e + 1) i

theorem fractional_part_in_unit_interval {γ e : ℝ} : 0 ≤ fractional_part_gamma_over_4e γ e ∧ fractional_part_gamma_over_4e γ e < 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem floor_plus_frac_equals_value {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    (rounded_gamma_over_4e γ e : ℝ) + fractional_part_gamma_over_4e γ e = γ / (4 * e) + 1 / 2 := by
  have hx : 0 ≤ γ / (4 * e) + 1 / 2 := by positivity
  unfold rounded_gamma_over_4e fractional_part_gamma_over_4e
  rw [natCast_floor_eq_intCast_floor hx, Int.floor_add_fract]

theorem gamma_recovered_from_floor_and_frac {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    γ = 4 * e * ((rounded_gamma_over_4e γ e : ℝ) + fractional_part_gamma_over_4e γ e) - 2 * e := by
  have coroot_commutes_with_other_e : e ≠ 0 := he.ne'
  have h4 : 4 * e * (γ / (4 * e)) = γ := by field_simp
  rw [floor_plus_frac_equals_value hγ he, mul_add, h4]
  ring

theorem interpolated_penalty_vanishes_beyond_rounded {γ e : ℝ} {i : ℕ} (hi : rounded_gamma_over_4e γ e ≤ i) : linear_interpolation_of_penalty γ e i = 0 := by
  unfold linear_interpolation_of_penalty quadratic_penalty
  have hb : (rounded_gamma_over_4e γ e : ℝ) ≤ i := by exact_mod_cast hi
  have h1 : max ((rounded_gamma_over_4e γ e : ℝ) - ((i : ℝ) + 1)) 0 = 0 := max_eq_right (by linarith)
  have h2 : max (((rounded_gamma_over_4e γ e + 1 : ℕ) : ℝ) - ((i : ℝ) + 1)) 0 = 0 :=
    max_eq_right (by push_cast; linarith)
  rw [h1, h2]
  ring

theorem formula_depth_threshold_counting_2 {γ e : ℝ} {j s : ℕ} (h : rounded_gamma_over_4e γ e = j + s + 1) :
    linear_interpolation_of_penalty γ e j =
      2 * e * ((1 - fractional_part_gamma_over_4e γ e) * (s : ℝ) ^ 2 + fractional_part_gamma_over_4e γ e * ((s : ℝ) + 1) ^ 2) := by
  unfold linear_interpolation_of_penalty quadratic_penalty
  rw [h]
  have h1 : ((j + s + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s := by push_cast; ring
  have h2 : ((j + s + 1 + 1 : ℕ) : ℝ) - ((j : ℝ) + 1) = s + 1 := by push_cast; ring
  rw [h1, h2, max_eq_left (by positivity), max_eq_left (by positivity)]
  ring

theorem formula_depth_threshold_counting_3 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : rounded_gamma_over_4e γ e = i + s + 1) :
    fin_pred γ (linear_interpolation_of_penalty γ e) i =
      2 * e * ((1 - fractional_part_gamma_over_4e γ e) * ((s : ℝ) + 1) ^ 2 + fractional_part_gamma_over_4e γ e * ((s : ℝ) + 2) ^ 2) := by
  rcases i with _ | k
  · have hg := gamma_recovered_from_floor_and_frac hγ he
    have hb : (rounded_gamma_over_4e γ e : ℝ) = s + 1 := by rw [hs]; push_cast; ring
    rw [hb] at hg
    show linear_interpolation_of_penalty γ e 0 + max γ 0 = _
    rw [max_eq_left hγ, formula_depth_threshold_counting_2 hs]
    linear_combination hg
  · show linear_interpolation_of_penalty γ e k = _
    rw [formula_depth_threshold_counting_2 (j := k) (s := s + 1) (by omega)]
    push_cast
    ring

theorem upper_bound_depth_threshold_counting_2 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i : ℕ} (hi : rounded_gamma_over_4e γ e ≤ i) :
    fin_pred γ (linear_interpolation_of_penalty γ e) i ≤ 2 * e * fractional_part_gamma_over_4e γ e := by
  obtain ⟨hy0, hy1⟩ := fractional_part_in_unit_interval (γ := γ) (e := e)
  rcases i with _ | k
  · have corollary_Q : rounded_gamma_over_4e γ e = 0 := by omega
    have hg := gamma_recovered_from_floor_and_frac                    hγ he
    rw [corollary_Q] at hg
    push_cast at hg
    show linear_interpolation_of_penalty γ e 0 + max γ 0 ≤        _
    rw [interpolated_penalty_vanishes_beyond_rounded hi, max_eq_left           hγ]
    nlinarith [mul_lt_mul_of_pos_left     hy1 he]
  · show linear_interpolation_of_penalty γ e k ≤ _
    by_cases hk : rounded_gamma_over_4e γ e ≤ k
    · rw [interpolated_penalty_vanishes_beyond_rounded hk]
      exact mul_nonneg (by linarith) hy0
    · rw [formula_depth_threshold_counting_2 (j := k) (s := 0) (by omega)]
      push_cast
      apply le_of_eq
      ring

theorem max_avg_minus_e_formula {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) {i s : ℕ}
    (hs : rounded_gamma_over_4e γ e = i + s + 1) :
    max ((fin_pred γ (linear_interpolation_of_penalty γ e) i + linear_interpolation_of_penalty γ e i) / 2 - e) 0 =
      2 * e * ((1 - fractional_part_gamma_over_4e γ e) * ((s : ℝ) * (s + 1)) + fractional_part_gamma_over_4e γ e * (((s : ℝ) + 1) * (s + 2))) := by
  obtain ⟨hy0, hy1⟩ := fractional_part_in_unit_interval (γ := γ) (e := e)
  have one_sub_y_ne_zero : 0 ≤ 1 - fractional_part_gamma_over_4e γ e := by linarith
  rw [formula_depth_threshold_counting_3 hγ he hs, formula_depth_threshold_counting_2 hs, max_eq_left]
  · ring
  · nlinarith [mul_nonneg (mul_nonneg he.le one_sub_y_ne_zero) (by positivity : (0 : ℝ) ≤ (s : ℝ) * (s + 1)),
      mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((s : ℝ) + 1) * (s + 2))]

theorem max_consecutive_avg_minus_e_formula {γ e : ℝ} (he : 0 < e) {i s : ℕ} (hs : rounded_gamma_over_4e γ e = i + s + 1) :
    max ((linear_interpolation_of_penalty γ e i + linear_interpolation_of_penalty γ e (i + 1)) / 2 - e) 0 =
      2 * e * ((1 - fractional_part_gamma_over_4e γ e) * (((s : ℝ) - 1) * s) + fractional_part_gamma_over_4e γ e * ((s : ℝ) * (s + 1))) := by
  obtain ⟨hy0, hy1⟩ := fractional_part_in_unit_interval (γ := γ) (e := e)
  have one_sub_y_ne_zero : 0 ≤ 1 - fractional_part_gamma_over_4e γ e := by linarith
  rcases s with _ | t
  · rw [formula_depth_threshold_counting_2 (s := 0) hs, interpolated_penalty_vanishes_beyond_rounded (by omega : rounded_gamma_over_4e γ e ≤ i + 1),
      max_eq_right]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_lt_mul_of_pos_left hy1 he]
  · rw [formula_depth_threshold_counting_2 hs,
      formula_depth_threshold_counting_2 (j := i + 1) (s := t) (by omega), max_eq_left]
    · push_cast
      ring
    · push_cast
      nlinarith [mul_nonneg (mul_nonneg he.le one_sub_y_ne_zero) (by positivity : (0 : ℝ) ≤ (t : ℝ) * (t + 1)),
        mul_nonneg (mul_nonneg he.le hy0) (by positivity : (0 : ℝ) ≤ ((t : ℝ) + 1) * (t + 2))]

theorem idempotent_depth_threshold_counting {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) :
    scaled_length γ e (linear_interpolation_of_penalty γ e) = linear_interpolation_of_penalty γ e := by
  funext i
  obtain ⟨hy0, hy1⟩ := fractional_part_in_unit_interval (γ := γ) (e := e)
  show (max ((fin_pred γ (linear_interpolation_of_penalty γ e) i + linear_interpolation_of_penalty γ e i) / 2 - e) 0 +
      max ((linear_interpolation_of_penalty γ e i + linear_interpolation_of_penalty γ e (i + 1)) / 2 - e) 0) / 2 = linear_interpolation_of_penalty γ e i
  rcases le_or_gt (rounded_gamma_over_4e γ e) i with hib | hib
  · have hP := upper_bound_depth_threshold_counting_2 hγ he hib
    have h_vanishing_7 : e * fractional_part_gamma_over_4e γ e < e := by nlinarith [mul_lt_mul_of_pos_left hy1 he]
    rw [interpolated_penalty_vanishes_beyond_rounded hib, interpolated_penalty_vanishes_beyond_rounded (by omega : rounded_gamma_over_4e γ e ≤ i + 1)]
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    ring
  · obtain ⟨s, hs⟩ : ∃ s, rounded_gamma_over_4e γ e = i + s + 1 := ⟨rounded_gamma_over_4e γ e - i - 1, by omega⟩
    rw [max_avg_minus_e_formula hγ he hs, max_consecutive_avg_minus_e_formula he hs, formula_depth_threshold_counting_2 hs]
    ring

theorem nonneg_depth_threshold_counting_2 {γ e : ℝ} (he : 0 < e) (i : ℕ) : 0 ≤ linear_interpolation_of_penalty γ e i := by
  obtain ⟨hy0, hy1⟩ := fractional_part_in_unit_interval (γ := γ) (e := e)
  have one_sub_y_ne_zero : 0 ≤ 1 - fractional_part_gamma_over_4e γ e := by linarith
  unfold linear_interpolation_of_penalty quadratic_penalty
  exact add_nonneg (mul_nonneg one_sub_y_ne_zero (by positivity)) (mul_nonneg hy0 (by positivity))

theorem lower_bound_depth_threshold_counting {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    (max (γ - 4 * e * (i + 1 / 2)) 0) ^ 2 ≤ 8 * e * linear_interpolation_of_penalty γ e i := by
  obtain ⟨hy0, hy1⟩ := fractional_part_in_unit_interval (γ := γ) (e := e)
  have one_sub_y_ne_zero : 0 ≤ 1 - fractional_part_gamma_over_4e γ e := by linarith
  have hg := gamma_recovered_from_floor_and_frac hγ he
  rcases le_or_gt (rounded_gamma_over_4e γ e) i with hib | hib
  · have hb : (rounded_gamma_over_4e γ e : ℝ) ≤ i := by exact_mod_cast hib
    have hneg : γ - 4 * e * ((i : ℝ) + 1 / 2) ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hb he.le, mul_lt_mul_of_pos_left hy1 he]
    rw [interpolated_penalty_vanishes_beyond_rounded hib, max_eq_right          hneg]
    norm_num
  · obtain ⟨s, hs⟩ : ∃ s, rounded_gamma_over_4e γ e = i + s + 1 := ⟨rounded_gamma_over_4e γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * ((i : ℝ) + 1 / 2) = 4 * e * ((s : ℝ) + fractional_part_gamma_over_4e γ e) := by
      linear_combination hg
    rw [formula_depth_threshold_counting_2 hs, hpos,
      max_eq_left (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))]
    nlinarith [mul_nonneg (mul_nonneg he.le he.le) (mul_nonneg hy0 one_sub_y_ne_zero)]

theorem upper_bound_depth_threshold_counting_3 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (i : ℕ) :
    8 * e * linear_interpolation_of_penalty γ e i ≤ (max (γ - 4 * e * i) 0) ^ 2 := by
  obtain ⟨hy0, hy1⟩ := fractional_part_in_unit_interval (γ := γ) (e := e)
  have hg := gamma_recovered_from_floor_and_frac hγ he
  rcases le_or_gt (rounded_gamma_over_4e γ e) i with hib | hib
  · rw [interpolated_penalty_vanishes_beyond_rounded hib, mul_zero]
    positivity
  · obtain ⟨s, hs⟩ : ∃ s, rounded_gamma_over_4e γ e = i + s + 1 := ⟨rounded_gamma_over_4e γ e - i - 1, by omega⟩
    rw [hs] at hg
    push_cast at hg
    have hpos : γ - 4 * e * (i : ℝ) = 4 * e * ((s : ℝ) + fractional_part_gamma_over_4e γ e) + 2 * e := by
      linear_combination hg
    rw [formula_depth_threshold_counting_2 hs, hpos,
      max_eq_left (add_nonneg (mul_nonneg (by linarith) (add_nonneg (Nat.cast_nonneg s) hy0))
        (by linarith))]
    nlinarith [mul_nonneg (mul_self_nonneg e) (sq_nonneg (fractional_part_gamma_over_4e γ e)),
      mul_nonneg (mul_self_nonneg e) (Nat.cast_nonneg (α := ℝ) s), mul_self_nonneg e]

theorem le_depth_threshold_counting {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) : fold_list γ e N ≤ linear_interpolation_of_penalty γ e := by
  induction N with
  | zero => exact fun i => nonneg_depth_threshold_counting_2 he i
  | succ n ih =>
    have hs : fold_list γ e (n + 1) = scaled_length γ e (fold_list γ e n) := Function.iterate_succ_apply' _ _ _
    rw [hs]
    calc scaled_length γ e (fold_list γ e n) ≤ scaled_length γ e (linear_interpolation_of_penalty γ e) := mono_weighted_analytic_order_sum le_rfl ih
      _ = linear_interpolation_of_penalty γ e := idempotent_depth_threshold_counting hγ he

theorem vanishes_depth_threshold_counting {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 < e) (N : ℕ) {i : ℕ}
    (hi : rounded_gamma_over_4e γ e ≤ i) : fold_list γ e N i = 0 :=
  le_antisymm ((le_depth_threshold_counting hγ he N i).trans (interpolated_penalty_vanishes_beyond_rounded hi).le) (nonneg_depth_threshold_counting_3 γ e N i)

theorem vanishes_explicit {γ e : ℝ} (he : 0 < e) (N : ℕ) {i : ℕ} (hi : γ / (4 * e) + 1 / 2 ≤ i) :
    fold_list γ e N i = 0 := by
  rcases le_or_gt γ 0 with hγ | hγ
  · simp [nonpos_gamma_zero hγ he.le N]
  · exact vanishes_depth_threshold_counting hγ.le he N (Nat.floor_le_of_le hi)

end additive_combinatorics_sieve.CoefficientData
