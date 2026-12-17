import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.explicit_bound_expression

namespace invariant_function_structure
namespace zeta_zero_counting_bounds

open Complex

private lemma real_inequality_bound_zeta_zero_counting_bounds (l n s L t u K A B : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hs : 54.7 ≤ s) (complexification_tensor_lift_2 : 7.95 ≤ L) (hL2 : L ≤ 0.2 * s) (height_of_finite_family_nonneg : 0 ≤ t) (ht : t * t = s)
    (hu : u ≤ s) (hK : 2.77 ≤ K) (h_poly_coeff_nonneg : 0 ≤ A) (hA : A ≤ L) (hB0 : 0 ≤ B)
    (hB : B ≤ L / K - 1) :
    (s * (l * (4 / 25 * L + 5 / 2) + n * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) + 6) +
        (l + n + 1) * (L ^ 2 / 50 + 16 / 5 * L + 20) + n * (7 / 5 * s + 2 * u * L)) / L +
      33 * n + 2 / 25 * n * s +
      (4 / 25 * l + 3 / 10 * n) * (4 * s / L + 2 * t / K) +
      (5 / 2 * l + 8 * n + 6) * (8 * s / L ^ 2 + 2 * t / K ^ 2) +
      11 / 5 * n * u + (l + n + 1) * (A / 50 + 16 / 5 * B + 20 / K) + 3 ≤
    3 / 2 * s * (l + n * L) := by
  have h_pow_pos_6 : 0 < L := by linarith
  have abs_norm_pos_4 : 0 < K := by linarith
  have hs0 : 0 ≤ s := by linarith
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = L⁻¹ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = K⁻¹ := ⟨_, rfl⟩
  have h_support_finite_3 : L * m = 1 := by rw [hm]; exact mul_inv_cancel₀ h_pow_pos_6.ne'
  have h_field_le : K * k = 1 := by rw [hk]; exact mul_inv_cancel₀ abs_norm_pos_4.ne'
  have hm0 : 0 ≤ m := by rw [hm]; exact inv_nonneg.mpr h_pow_pos_6.le
  have transition_matrix_existence : 0 ≤ k := by rw [hk]; exact inv_nonneg.mpr abs_norm_pos_4.le
  have hm1 : m * 7.95 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left complexification_tensor_lift_2 hm0, h_support_finite_3]
  have from_membership : k * 2.77 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hK transition_matrix_existence, h_field_le]
  have exponential_inverse_for_level_two : m ^ 2 * 63.2025 ≤ 1 := by nlinarith only [hm1, hm0]
  have transfer_prop_a : k ^ 2 * 7.6729 ≤ 1 := by nlinarith only [from_membership, transition_matrix_existence]
  have hB' : B ≤ L * k - 1 := by rw [hk, ← div_eq_mul_inv]; exact hB
  have f1 : s * L * m = s := by rw [mul_assoc, h_support_finite_3, mul_one]
  have f2 : L ^ 2 * m = L := by rw [sq, mul_assoc, h_support_finite_3, mul_one]
  have pair_product_some_none_is_coord : s * L ^ 2 * m = s * L := by rw [mul_assoc, f2]
  have h_coeff_eq_12 : u * L * m = u := by rw [mul_assoc, h_support_finite_3, mul_one]
  have l_fixes_vector_c := mul_le_mul_of_nonneg_left hm1 hs0
  have bracket_mul_vec_commute_phi := mul_le_mul_of_nonneg_left exponential_inverse_for_level_two hs0
  have bracket_c_a_zero := mul_le_mul_of_nonneg_left from_membership height_of_finite_family_nonneg
  have G_property_6 := mul_le_mul_of_nonneg_left transfer_prop_a height_of_finite_family_nonneg
  have g_satisfies_property_8 := mul_le_mul_of_nonneg_left from_membership h_pow_pos_6.le
  have symmetry_instance := mul_le_mul_of_nonneg_left complexification_tensor_lift_2 hs0
  have main_hypothesis_bundle_instance : t * 7.39 ≤ s := by nlinarith only [sq_nonneg (t - 7.39), ht, hs]
  have g1 : 0 ≤ s * m := mul_nonneg hs0 hm0
  have g2 : 0 ≤ s * m ^ 2 := mul_nonneg hs0 (sq_nonneg m)
  have eta2_over_eta3_cubed : 0 ≤ t * k := mul_nonneg height_of_finite_family_nonneg transition_matrix_existence
  have analytic_zeta_polynomial_dependence_result : 0 ≤ t * k ^ 2 := mul_nonneg height_of_finite_family_nonneg (sq_nonneg k)
  obtain ⟨compatible_subring_structure, h_span_ideal⟩ : ∃ c : ℝ, c = s * (4 / 25 * L + 5 / 2) * m + (L ^ 2 / 50 + 16 / 5 * L + 20) * m +
      4 / 25 * (4 * s * m + 2 * t * k) + 5 / 2 * (8 * s * m ^ 2 + 2 * t * k ^ 2) +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨differential_matrix_data, hc_le_n⟩ : ∃ c : ℝ, c = (s * (L ^ 2 / 25 + 3 / 10 * L + 13 / 2) +
      (L ^ 2 / 50 + 16 / 5 * L + 20) + (7 / 5 * s + 2 * u * L)) * m + 33 + 2 / 25 * s +
      3 / 10 * (4 * s * m + 2 * t * k) + 8 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + 11 / 5 * u +
      (A / 50 + 16 / 5 * B + 20 * k) := ⟨_, rfl⟩
  obtain ⟨C0, valuation_compat_2⟩ : ∃ c : ℝ, c = (s * 6 + (L ^ 2 / 50 + 16 / 5 * L + 20)) * m +
      6 * (8 * s * m ^ 2 + 2 * t * k ^ 2) + (A / 50 + 16 / 5 * B + 20 * k) + 3 := ⟨_, rfl⟩
  have reindex_family_via_equiv_structure_transfer_via_reindexing : compatible_subring_structure ≤ 3 / 2 * s := by
    rw [h_span_ideal]; linarith
  have ball_norm_equivalence : differential_matrix_data + C0 ≤ 3 / 2 * s * L := by
    rw [hc_le_n, valuation_compat_2]; linarith
  have index_three : 0 ≤ C0 := by
    rw [valuation_compat_2]; linarith
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by linarith
  have q_bracket_bound := mul_le_mul_of_nonneg_left reindex_family_via_equiv_structure_transfer_via_reindexing hl
  have pm_identity := mul_le_mul_of_nonneg_left ball_norm_equivalence quadratic_form_real_part_nonnegativity
  have ev_negation_identity := mul_le_mul_of_nonneg_right hn index_three
  calc _ = l * compatible_subring_structure + n * differential_matrix_data + C0 := by rw [h_span_ideal, hc_le_n, valuation_compat_2, hm, hk]; ring
    _ ≤ 3 / 2 * s * (l + n * L) := by linarith   only [q_bracket_bound, pm_identity, ev_negation_identity]

theorem asymptotic_upper_bound (l n x : ℝ) (hl : 0 ≤ l) (hn : 1 ≤ n) (hx : 3000 ≤ x) :
    explicit_bound_expression l n x ≤ 3 / 2 * √x * (l + n * Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 ≤ √x := Real.sqrt_nonneg x
  have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
  have hs : 54.7 ≤ √x := by nlinarith
  have h_log_two_nonneg := Real.log_two_gt_d9
  have hK : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
  have complexification_tensor_lift_2 : 7.95 ≤ Real.log x := by
    have theta_pow_bound : Real.log 3000 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hp : Real.log ((2 : ℝ) ^ 115) ≤ Real.log ((3000 : ℝ) ^ 10) :=
      Real.log_le_log (by positivity) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at hp
    push_cast at hp
    linarith
  have height_of_finite_family_nonneg : 0 ≤ x ^ (1 / 4 : ℝ) := Real.rpow_nonneg hx0.le _
  have ht : x ^ (1 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = √x := by
    rw [← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have h_pow_quarter_bound : x ^ (1 / 4 : ℝ) * 7.39 ≤ √x := by
    nlinarith only [sq_nonneg (x ^ (1 / 4 : ℝ) - 7.39), ht, hs]
  have h_exp_growth : Real.log x = 4 * Real.log (x ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow hx0]; ring
  have h_t_pos : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have w_log_t : Real.log (x ^ (1 / 4 : ℝ)) * Real.exp 1 ≤ x ^ (1 / 4 : ℝ) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (1 / 4 : ℝ)) - 1)
    rw [Real.exp_sub, Real.exp_log h_t_pos] at h
    rw [← le_div_iff₀ (Real.exp_pos 1)]
    linarith
  have he := Real.exp_one_gt_d9
  have h_finite_family : 0 ≤ Real.log (x ^ (1 / 4 : ℝ)) := by linarith
  have hL2 : Real.log x ≤ 0.2 * √x := by
    have := mul_le_mul_of_nonneg_left he.le h_finite_family
    linarith
  have hu : x ^ (1 / 3 : ℝ) ≤ √x := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h_box_count_ineq : 2.77 ≤ Real.log 16 := by rw [hK]; linarith
  have h_poly_coeff_nonneg : 0 ≤ Real.log (x / 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hA : Real.log (x / 16) ≤ Real.log x := Real.log_le_log (by positivity) (by linarith)
  have hKL : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
  have hB0 : 0 ≤ Real.log (Real.log x / Real.log 16) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hB : Real.log (Real.log x / Real.log 16) ≤ Real.log x / Real.log 16 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
  unfold explicit_bound_expression
  exact real_inequality_bound_zeta_zero_counting_bounds l n (√x) (Real.log x) (x ^ (1 / 4 : ℝ)) (x ^ (1 / 3 : ℝ))
    (Real.log 16) (Real.log (x / 16)) (Real.log (Real.log x / Real.log 16)) hl hn hs complexification_tensor_lift_2 hL2
    height_of_finite_family_nonneg ht hu h_box_count_ineq h_poly_coeff_nonneg hA hB0 hB

end zeta_zero_counting_bounds
end invariant_function_structure
