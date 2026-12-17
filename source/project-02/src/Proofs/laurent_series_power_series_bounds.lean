import Mathlib

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.laurent_series_bounds

private theorem summable_power_series_unit_ball {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    Summable fun k : ℕ => c k * s ^ k := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => ‖s‖ ^ k)
    (summable_geometric_of_lt_one (norm_nonneg _) hs) (fun k => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (hc k)

private theorem laurent_series_index_shift {a : ℕ} {y : ℂ⸨X⸩} (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) {s : ℂ}
    (hs : s ≠ 0) :
    ∑' n : ℤ, y.coeff n * s ^ n = s ^ (-(a : ℤ)) * ∑' k : ℕ, y.coeff ((k : ℤ) - a) * s ^ k := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - a := by
    intro i j hij
    simpa using hij
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · congr 1
    ext k
    rw [sub_eq_neg_add, zpow_add₀ hs, zpow_natCast]
    ring
  · intro n hn
    have hn' : y.coeff n ≠ 0 := left_ne_zero_of_mul hn
    have : -(a : ℤ) ≤ n := by
      by_contra h
      exact hn' (hy0 n (lt_of_not_ge h))
    refine ⟨(n + a).toNat, ?_⟩
    simp only
    rw [Int.toNat_of_nonneg (by omega)]
    ring

private theorem power_series_tail_bound {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s : ℂ} (hs : ‖s‖ < 1) :
    ‖(∑' k : ℕ, c k * s ^ k) - c 0‖ ≤ ‖s‖ / (1 - ‖s‖) := by
  have hsum := summable_power_series_unit_ball hc hs
  rw [hsum.tsum_eq_zero_add]
  simp only [pow_zero, mul_one, add_sub_cancel_left]
  have hg : HasSum (fun k : ℕ => ‖s‖ * ‖s‖ ^ k) (‖s‖ * (1 - ‖s‖)⁻¹) :=
    (hasSum_geometric_of_lt_one (norm_nonneg _) hs).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (div_eq_mul_inv _ _).symm)
  rw [norm_mul, norm_pow, pow_succ']
  calc ‖c (k + 1)‖ * (‖s‖ * ‖s‖ ^ k) ≤ 1 * (‖s‖ * ‖s‖ ^ k) := by
        gcongr
        exact hc _
    _ = ‖s‖ * ‖s‖ ^ k := one_mul _

private theorem power_series_lipschitz {c : ℕ → ℂ} (hc : ∀ k, ‖c k‖ ≤ 1) {s t : ℂ}
    (hs : ‖s‖ ≤ 1 / 20) (ht : ‖t‖ ≤ 1 / 20) :
    ‖(∑' k : ℕ, c k * s ^ k) - ∑' k : ℕ, c k * t ^ k‖ ≤ 10 / 9 * ‖s - t‖ := by
  have hs1 : ‖s‖ < 1 := by linarith
  have height_eq_one_when_in_ring : ‖t‖ < 1 := by linarith
  have hS := summable_power_series_unit_ball hc hs1
  have hT := summable_power_series_unit_ball hc height_eq_one_when_in_ring
  rw [hS.tsum_eq_zero_add, hT.tsum_eq_zero_add]
  simp only [pow_zero, mul_one]
  rw [add_sub_add_left_eq_sub,
    ← ((summable_nat_add_iff 1).mpr hS).tsum_sub ((summable_nat_add_iff 1).mpr hT)]
  have hg : HasSum (fun k : ℕ => ‖s - t‖ * (1 / 10 : ℝ) ^ k) (‖s - t‖ * (1 - 1 / 10)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (tsum_of_norm_bounded hg fun k => ?_).trans (le_of_eq (by ring))
  rw [← mul_sub, norm_mul, ← geom_sum₂_mul, norm_mul]
  have h_geom_sum : ‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 10 : ℝ) ^ k := by
    refine (norm_sum_le _ _).trans ?_
    have log_height_bound : ∀ i ∈ Finset.range (k + 1), ‖s ^ i * t ^ (k + 1 - 1 - i)‖ ≤ (1 / 20 : ℝ) ^ k := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [norm_mul, norm_pow, norm_pow]
      calc ‖s‖ ^ i * ‖t‖ ^ (k + 1 - 1 - i) ≤ (1 / 20 : ℝ) ^ i * (1 / 20 : ℝ) ^ (k + 1 - 1 - i) := by
            gcongr
        _ = (1 / 20 : ℝ) ^ k := by
            rw [← pow_add]
            congr 1
            omega
    refine (Finset.sum_le_card_nsmul _ _ _ log_height_bound).trans ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    calc ((k + 1 : ℕ) : ℝ) * (1 / 20 : ℝ) ^ k ≤ 2 ^ k * (1 / 20 : ℝ) ^ k := by gcongr
      _ = (1 / 10 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc ‖c (k + 1)‖ * (‖∑ i ∈ Finset.range (k + 1), s ^ i * t ^ (k + 1 - 1 - i)‖ * ‖s - t‖)
      ≤ 1 * ((1 / 10 : ℝ) ^ k * ‖s - t‖) := by
        gcongr
        exact hc _
    _ = ‖s - t‖ * (1 / 10 : ℝ) ^ k := by ring

theorem laurent_series_nonvanishing {k : ℕ} {z : ℂ⸨X⸩} (hz : z.coeff (-(k : ℤ)) = 1) (norm_nonneg_z : ∀ n < -(k : ℤ), z.coeff n = 0)
    (coordinate_satisfies_H : ∀ n, ‖z.coeff n‖ ≤ 1) {s : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 2) :
    ∑' n : ℤ, z.coeff n * s ^ n ≠ 0 := by
  rw [laurent_series_index_shift norm_nonneg_z hs0]
  refine mul_ne_zero (zpow_ne_zero _ hs0) fun h0 => ?_
  have hb := power_series_tail_bound (c := fun j : ℕ => z.coeff ((j : ℤ) - k)) (fun j => coordinate_satisfies_H _)
    (s := s) (by linarith)
  simp only [Nat.cast_zero, zero_sub, hz] at hb
  rw [h0, zero_sub, norm_neg, norm_one] at hb
  have hpos : 0 < 1 - ‖s‖ := by linarith
  rw [le_div_iff₀ hpos] at hb
  linarith

theorem ideal_sheaf_mul_cancellation_eq {a : ℕ} {y z : ℂ⸨X⸩} (hy : y.coeff (-(a : ℤ)) = 1)
    (hy0 : ∀ n < -(a : ℤ), y.coeff n = 0) (hz : z.coeff (-((a + 1 : ℕ) : ℤ)) = 1)
    (norm_nonneg_z : ∀ n < -((a + 1 : ℕ) : ℤ), z.coeff n = 0) (hy1 : ∀ n, ‖y.coeff n‖ ≤ 1)
    (coordinate_satisfies_H : ∀ n, ‖z.coeff n‖ ≤ 1) {s t : ℂ} (hs0 : s ≠ 0) (hs : ‖s‖ < 1 / 20) (height_of_finite_family_nonneg : t ≠ 0)
    (ht : ‖t‖ < 1 / 20)
    (h : (∑' n : ℤ, y.coeff n * s ^ n) * (∑' n : ℤ, z.coeff n * t ^ n) =
      (∑' n : ℤ, y.coeff n * t ^ n) * (∑' n : ℤ, z.coeff n * s ^ n)) : s = t := by
  set cayley_transform_cayley_transform_exponential : ℕ → ℂ := fun j => y.coeff ((j : ℤ) - a) with h_smul_eq_2
  set char_zero_extension : ℕ → ℂ := fun j => z.coeff ((j : ℤ) - ((a + 1 : ℕ) : ℤ)) with hcz
  have param_y_bound : ∀ j, ‖cayley_transform_cayley_transform_exponential j‖ ≤ 1 := fun j => hy1 _
  have v_aeval_eq_one : ∀ j, ‖char_zero_extension j‖ ≤ 1 := fun j => coordinate_satisfies_H _
  have h_cayley_zero : cayley_transform_cayley_transform_exponential 0 = 1 := by simp [h_smul_eq_2, hy]
  have char_zero_eq_one_x : char_zero_extension 0 = 1 := by simp only [hcz, Nat.cast_zero, zero_sub]; exact hz
  rw [laurent_series_index_shift hy0 hs0, laurent_series_index_shift hy0 height_of_finite_family_nonneg, laurent_series_index_shift norm_nonneg_z hs0,
    laurent_series_index_shift norm_nonneg_z height_of_finite_family_nonneg] at h
  set false_side_finset := ∑' k : ℕ, cayley_transform_cayley_transform_exponential k * s ^ k
  set tau_membership_condition := ∑' k : ℕ, cayley_transform_cayley_transform_exponential k * t ^ k
  set definable_by_bounded_degree_polynomials := ∑' k : ℕ, char_zero_extension k * s ^ k
  set is_admissible_algebraic_number := ∑' k : ℕ, char_zero_extension k * t ^ k
  have log_height_upper_bound_height_bounds_and_monotonicity : s ^ (-(a : ℤ)) = s * s ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ hs0]; congr 1; push_cast; ring
  have h_height_pair_u_one : t ^ (-(a : ℤ)) = t * t ^ (-((a + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ height_of_finite_family_nonneg]; congr 1; push_cast; ring
  rw [log_height_upper_bound_height_bounds_and_monotonicity, h_height_pair_u_one] at h
  have hu : s ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hs0
  have frame_derivative_formula : t ^ (-((a + 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ height_of_finite_family_nonneg
  have key : s * false_side_finset * is_admissible_algebraic_number = t * tau_membership_condition * definable_by_bounded_degree_polynomials := by
    have : s ^ (-((a + 1 : ℕ) : ℤ)) * t ^ (-((a + 1 : ℕ) : ℤ)) * (s * false_side_finset * is_admissible_algebraic_number - t * tau_membership_condition * definable_by_bounded_degree_polynomials) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 (mul_ne_zero hu frame_derivative_formula)
    · exact sub_eq_zero.mp h1
  have hs' : ‖s‖ ≤ 1 / 20 := hs.le
  have ht' : ‖t‖ ≤ 1 / 20 := ht.le
  have h_j_bound_5 : ∀ w : ℂ, ‖w‖ ≤ 1 / 20 → ‖w‖ / (1 - ‖w‖) ≤ 1 / 19 := by
    intro w hw
    rw [div_le_iff₀ (by linarith)]
    linarith
  have exponential_size_bound : ‖false_side_finset - 1‖ ≤ 1 / 19 := by
    have := power_series_tail_bound param_y_bound (s := s) (by linarith); rw [h_cayley_zero] at this
    exact this.trans (h_j_bound_5 s hs')
  have product_le_exponential : ‖is_admissible_algebraic_number - 1‖ ≤ 1 / 19 := by
    have := power_series_tail_bound v_aeval_eq_one (s := t) (by linarith); rw [char_zero_eq_one_x] at this
    exact this.trans (h_j_bound_5 t ht')
  have card_le_two_pow_threshold : ‖definable_by_bounded_degree_polynomials - 1‖ ≤ 1 / 19 := by
    have := power_series_tail_bound v_aeval_eq_one (s := s) (by linarith); rw [char_zero_eq_one_x] at this
    exact this.trans (h_j_bound_5 s hs')
  have l1 : ‖tau_membership_condition - false_side_finset‖ ≤ 10 / 9 * ‖s - t‖ := by
    rw [norm_sub_rev]; exact power_series_lipschitz param_y_bound hs' ht'
  have q_times_H1_times_exp_le_H1_pi : ‖definable_by_bounded_degree_polynomials - is_admissible_algebraic_number‖ ≤ 10 / 9 * ‖s - t‖ := power_series_lipschitz v_aeval_eq_one hs' ht'
  have finset_norm_bound : 18 / 19 ≤ ‖false_side_finset‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - false_side_finset); simp at this
    rw [norm_sub_rev] at exponential_size_bound; linarith [norm_sub_rev (1 : ℂ) false_side_finset]
  have false_side_bound : ‖false_side_finset‖ ≤ 20 / 19 := by
    have := norm_le_insert' false_side_finset 1; simp at this; linarith
  have h_norm_lower_bound : 18 / 19 ≤ ‖is_admissible_algebraic_number‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - is_admissible_algebraic_number); simp at this
    linarith [norm_sub_rev (1 : ℂ) is_admissible_algebraic_number]
  have h_norm_le : ‖definable_by_bounded_degree_polynomials‖ ≤ 20 / 19 := by
    have := norm_le_insert' definable_by_bounded_degree_polynomials 1; simp at this; linarith
  have truncated_expansion : (s - t) * (false_side_finset * is_admissible_algebraic_number) = t * ((tau_membership_condition - false_side_finset) * definable_by_bounded_degree_polynomials + false_side_finset * (definable_by_bounded_degree_polynomials - is_admissible_algebraic_number)) := by
    linear_combination key
  have hn := congrArg norm truncated_expansion
  rw [norm_mul, norm_mul, norm_mul] at hn
  have hd : ‖(tau_membership_condition - false_side_finset) * definable_by_bounded_degree_polynomials + false_side_finset * (definable_by_bounded_degree_polynomials - is_admissible_algebraic_number)‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) * 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 : ‖tau_membership_condition - false_side_finset‖ * ‖definable_by_bounded_degree_polynomials‖ ≤ 10 / 9 * ‖s - t‖ * (20 / 19) :=
      mul_le_mul l1 h_norm_le (norm_nonneg _) (by positivity)
    have e2 : ‖false_side_finset‖ * ‖definable_by_bounded_degree_polynomials - is_admissible_algebraic_number‖ ≤ 20 / 19 * (10 / 9 * ‖s - t‖) :=
      mul_le_mul false_side_bound q_times_H1_times_exp_le_H1_pi (norm_nonneg _) (by norm_num)
    linarith
  have H_product_rule : 18 / 19 * (18 / 19) ≤ ‖false_side_finset‖ * ‖is_admissible_algebraic_number‖ :=
    mul_le_mul finset_norm_bound h_norm_lower_bound (by norm_num) (norm_nonneg _)
  have hst : ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) := by
    calc ‖s - t‖ * (18 / 19 * (18 / 19)) ≤ ‖s - t‖ * (‖false_side_finset‖ * ‖is_admissible_algebraic_number‖) :=
          mul_le_mul_of_nonneg_left H_product_rule (norm_nonneg _)
      _ = ‖t‖ * ‖(tau_membership_condition - false_side_finset) * definable_by_bounded_degree_polynomials + false_side_finset * (definable_by_bounded_degree_polynomials - is_admissible_algebraic_number)‖ := hn
      _ ≤ 1 / 20 * (10 / 9 * ‖s - t‖ * (20 / 19) * 2) :=
          mul_le_mul ht' hd (norm_nonneg _) (by norm_num)
  have : ‖s - t‖ = 0 := by nlinarith [norm_nonneg (s - t)]
  exact sub_eq_zero.mp (norm_eq_zero.mp this)

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis.laurent_series_bounds
