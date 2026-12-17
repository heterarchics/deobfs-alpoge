module
public import Proofs.degree_bound_primitives
public import Proofs.log_height_bounds_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main

open bounded_height_framework.height_conjectures_and_cross_ratio bounded_height_framework.height_conjectures_and_cross_ratio.log_height_nat_bounds NumberField Height Real Module

namespace polynomial_inequality_d_J

theorem polynomial_inequality_d_J_2 (d J : ℝ) (hd : 1 ≤ d) (left_kernel_of_one_minus_eps : 0 ≤ J) :
    2 * (d - 1) * (d + 1) * (d ^ 2 + d ^ 4 + d) * J + d ^ 2 * log 2 * J ≤
      (2 * d ^ 2 * (d ^ 4 + d ^ 2 + d) + d ^ 2) * J := by
  have hX : 0 ≤ (d ^ 2 + d ^ 4 + d) * J := mul_nonneg (by positivity) left_kernel_of_one_minus_eps
  have h_log_two_nonneg : log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : 2 * (d - 1) * (d + 1) * ((d ^ 2 + d ^ 4 + d) * J) ≤ 2 * d ^ 2 * ((d ^ 2 + d ^ 4 + d) * J) :=
    mul_le_mul_of_nonneg_right (by nlinarith) hX
  have h2 : d ^ 2 * J * log 2 ≤ d ^ 2 * J * 1 :=
    mul_le_mul_of_nonneg_left h_log_two_nonneg (mul_nonneg (by positivity) left_kernel_of_one_minus_eps)
  nlinarith

end polynomial_inequality_d_J

open polynomial_inequality_d_J in
theorem five_hypotheses_chain_result : polynomial_inequality_d_J := by
  intro hFG h_transpose_commute hDL h_divisor_2 d F _ _ hd S J left_kernel_of_one_minus_eps hS hgen
  obtain ⟨T, hTS, hTcard, h_span_witness⟩ := hFG F S hgen
  obtain ⟨c, hc, theta_property⟩ := h_transpose_commute F T h_span_witness
  obtain ⟨n, hn, hnle, h_is_integral_14⟩ := exists_nat_le_mulHeight₁ (∑ t ∈ T, (c t : F) * t)
  have hθ := log_height_linear_combination_bound_log_height_nat_bounds F T c J left_kernel_of_one_minus_eps (fun t ht => hS t (hTS ht)) hc hTcard
  have hα := log_height_nat_mul_element_bound F _ n hn hnle
  have h1 := hDL F _ h_is_integral_14 (adjoin_preserved_by_nat_mul F _ n hn theta_property)
  have h2 := h_divisor_2 F ((n : F) * ∑ t ∈ T, (c t : F) * t)
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  have nonvanishing_log_representation := (log_le_log hdisc h1).trans h2
  subst hd
  have moller_column_decomposition : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have j_squared_eq_neg_one : (0 : ℝ) ≤ J := zero_le_one.trans left_kernel_of_one_minus_eps
  have hA : 2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ ((n : F) * ∑ t ∈ T, (c t : F) * t) ≤
      2 * ((finrank ℚ F : ℝ) - 1) * ((finrank ℚ F : ℝ) + 1) *
        ((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J := by
    have h3 : 0 ≤ 2 * ((finrank ℚ F : ℝ) - 1) := by linarith
    calc _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          logHeight₁ (∑ t ∈ T, (c t : F) * t)) := mul_le_mul_of_nonneg_left hα h3
      _ ≤ 2 * ((finrank ℚ F : ℝ) - 1) * (((finrank ℚ F : ℝ) + 1) *
          (((finrank ℚ F : ℝ) ^ 2 + (finrank ℚ F : ℝ) ^ 4 + finrank ℚ F) * J)) := by gcongr
      _ = _ := by ring
  have hB : (finrank ℚ F : ℝ) ^ 2 * log 2 ≤ (finrank ℚ F : ℝ) ^ 2 * log 2 * J :=
    le_mul_of_one_le_right (by positivity) left_kernel_of_one_minus_eps
  have hC := polynomial_inequality_d_J_2 (finrank ℚ F : ℝ) J moller_column_decomposition j_squared_eq_neg_one
  have hD : ((degree_bound_formula_height_bound_framework_5 (finrank ℚ F) : ℕ) : ℝ) =
      2 * (finrank ℚ F : ℝ) ^ 2 * ((finrank ℚ F : ℝ) ^ 4 + (finrank ℚ F : ℝ) ^ 2 + finrank ℚ F) +
        (finrank ℚ F : ℝ) ^ 2 := by
    unfold degree_bound_formula_height_bound_framework_5; push_cast; ring
  rw [hD]
  linarith

end bounded_height_framework.height_conjectures_and_cross_ratio.equal_sums_powers_main
