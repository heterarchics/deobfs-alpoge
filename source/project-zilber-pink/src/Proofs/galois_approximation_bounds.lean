module
public import Proofs.field_sieve_separation
public import Proofs.matroid_field_bridge
public import Proofs.mellin_cone_invariance
public import Proofs.field_galois_approximation_4
public import Proofs.projection_module_properties
public import Proofs.reduction_mod_prime_power
public import Proofs.covering_contraction_bounds
public import Proofs.vojta_integral_functional
public import Proofs.weighted_prime_exception
public import Proofs.zeta_frobenius_convergence
public import Proofs.lift_matrix_approximation
public import Proofs.projection_orth_decomp
public import Proofs.shifted_step_subobject

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ratio_bound_eighth {X Λ N : ℝ} (hX : 300 ≤ X) (hΛ : X ^ 10 ≤ Λ) (hN : N ≤ 20000 * X ^ 6) :
    N / (1 / (8 * X) * Λ) ≤ 1 / 8 := by
  have h_log_height_nonneg_3 : 0 < X := by linarith
  have h3 : (300 : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by norm_num) hX 3
  have h_iterate_le_3 : 0 ≤ X ^ 7 := by positivity
  have key : 1280000 * X ^ 7 ≤ Λ := by
    have h_g3_fixed : (1280000 : ℝ) ≤ X ^ 3 := le_trans (by norm_num) h3
    calc 1280000 * X ^ 7 ≤ X ^ 3 * X ^ 7 := mul_le_mul_of_nonneg_right h_g3_fixed h_iterate_le_3
      _ = X ^ 10 := by ring
      _ ≤ Λ := hΛ
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le (by positivity) key
  rw [div_le_iff₀ (by positivity)]
  have e : 1 / 8 * (1 / (8 * X) * Λ) = Λ / (64 * X) := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  have h1 : N * (64 * X) ≤ 20000 * X ^ 6 * (64 * X) := mul_le_mul_of_nonneg_right hN (by positivity)
  have e2 : 20000 * X ^ 6 * (64 * X) = 1280000 * X ^ 7 := by ring
  linarith only [h1, e2, key]

theorem house_bound_rational_integer (a : ℤ) (i i' : Fin 2) :
    NumberField.house (((modified_weights ((a : ℤ) : 𝓞 L)) i i' : 𝓞 L) : L) ≤ |(a : ℝ)| + 1 := by
  have h0 := NumberField.house_intCast (K := L) 0
  have h1 := NumberField.house_intCast (K := L) 1
  have ha := NumberField.house_intCast (K := L) (-a)
  simp only [Int.cast_zero, abs_zero, Int.cast_one, abs_one, Int.cast_neg, abs_neg] at h0 h1 ha
  have hab := abs_nonneg (a : ℝ)
  fin_cases i <;> fin_cases i' <;> simp [modified_weights, h0, h1, ha] <;> linarith

theorem matrix_determinant_difference (a a' : ℤ) :
    modified_weights ((a : ℤ) : 𝓞 L) 0 0 * modified_weights ((a' : ℤ) : 𝓞 L) 0 1 - modified_weights ((a : ℤ) : 𝓞 L) 0 1 * modified_weights ((a' : ℤ) : 𝓞 L) 0 0 =
      (((a - a' : ℤ)) : 𝓞 L) := by
  simp [modified_weights]
  ring

theorem parameter_domination_bounds {k R B T r : ℝ} (hk : 3 ≤ k) (hR : 0 ≤ R) (hB : 0 ≤ B) (hT : 1 ≤ T) (hrR : r ≤ R) :
    300 ≤ (k + 2) * (R + B + T + 100) ∧ k + T + R + B + 1 ≤ (k + 2) * (R + B + T + 100) ∧
      k * B ≤ (k + 2) * (R + B + T + 100) ∧ k * r ≤ (k + 2) * (R + B + T + 100) ∧
      2 * R + 1 ≤ (k + 2) * (R + B + T + 100) := by
  have h1 : 0 ≤ (k + 2) * (R + B + T + 100) - (k + 2) * 100 := by nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : k * r ≤ k * R := mul_le_mul_of_nonneg_left hrR (by linarith)
  nlinarith

theorem sqrt_bound_half_field_galois_approximation {d a : ℝ} (h : d ^ 2 ≤ a) (ha : a ≤ 1 / 2) (h0 : 0 ≤ d) : d ≤ 1 := by
  nlinarith

theorem log_product_bound_field_galois_approximation_2 {Hn k auxiliary_structure_analytic_functions_and_graded_rings : ℕ} {T R B pure_shimura_bounds_composite_structure : ℝ} (h_h_pos : (0 : ℝ) < Hn) (h_k_le_d : (0 : ℝ) < k) (h_u_pos : 0 < pure_shimura_bounds_composite_structure)
    (h_log_bound_48 : Real.log Hn ≤ T) (aux_le_r : (auxiliary_structure_analytic_functions_and_graded_rings : ℝ) ≤ R) (h_linear_map : (k : ℝ) + T + R + B + 1 ≤ pure_shimura_bounds_composite_structure) (hB0 : 0 ≤ B)
    (bound_lower_2 : (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings ≤ pure_shimura_bounds_composite_structure) (from_membership : (1 : ℝ) ≤ k) (r_nonneg : 0 ≤ R) :
    Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings) ≤ pure_shimura_bounds_composite_structure ∧ Real.log (2 * Hn * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings + 1)) ≤ 2 * pure_shimura_bounds_composite_structure := by
  have choice_q_H_pi_bound : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith only [this]
  have hL : Real.log (2 * Hn * k * auxiliary_structure_analytic_functions_and_graded_rings) ≤ pure_shimura_bounds_composite_structure := by
    rcases Nat.eq_zero_or_pos auxiliary_structure_analytic_functions_and_graded_rings with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero, Real.log_zero]
      exact h_u_pos.le
    · have h_one_le_aux : (1 : ℝ) ≤ auxiliary_structure_analytic_functions_and_graded_rings := by exact_mod_cast hpos
      rw [Real.log_mul (mul_pos (mul_pos      two_pos h_h_pos) h_k_le_d).ne' (lt_of_lt_of_le one_pos h_one_le_aux).ne',
        Real.log_mul (mul_pos two_pos         h_h_pos).ne' h_k_le_d.ne', Real.log_mul two_ne_zero h_h_pos.ne']
      have span_of_algebra_map_image := Real.log_le_sub_one_of_pos h_k_le_d
      have left_right_mul := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos h_one_le_aux)
      linarith only [choice_q_H_pi_bound, span_of_algebra_map_image, left_right_mul, h_log_bound_48, aux_le_r, h_linear_map, hB0]
  have hL2 : Real.log (2 * Hn * ((k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings + 1)) ≤ 2 * pure_shimura_bounds_composite_structure := by
    have hp1 : (0 : ℝ) < (k : ℝ) * auxiliary_structure_analytic_functions_and_graded_rings + 1 := by positivity
    rw [Real.log_mul (mul_pos two_pos h_h_pos).ne' hp1.ne', Real.log_mul two_ne_zero h_h_pos.ne']
    have m_divisible_by_three := Real.log_le_sub_one_of_pos hp1
    linarith only [choice_q_H_pi_bound, m_divisible_by_three, h_log_bound_48, bound_lower_2, h_linear_map, from_membership, r_nonneg, hB0]
  exact ⟨hL, hL2⟩

theorem ratio_bound_eighth_complex {D c B pure_shimura_bounds_composite_structure K Λ k T R : ℝ} (hK : K = 1 / (8 * pure_shimura_bounds_composite_structure)) (h_composite_bound : 300 ≤ pure_shimura_bounds_composite_structure) (hΛ : pure_shimura_bounds_composite_structure ^ 10 ≤ Λ)
    (h_support_bound_5 : c ≤ pure_shimura_bounds_composite_structure) (h_linear_map : k + T + R + B + 1 ≤ pure_shimura_bounds_composite_structure) (from_membership : 1 ≤ k) (r_nonneg : 0 ≤ R) (valuation_subring_integral : 0 ≤ T) (hS1 : 1 ≤ pure_shimura_bounds_composite_structure)
    (det_diophantine : pure_shimura_bounds_composite_structure ≤ pure_shimura_bounds_composite_structure ^ 4) (h_l_nonneg : 0 ≤ D) (h_card_le_bound : D ≤ pure_shimura_bounds_composite_structure) (h_u_pos : 0 < pure_shimura_bounds_composite_structure) :
    D * (B + 4 * pure_shimura_bounds_composite_structure ^ 4 + c * pure_shimura_bounds_composite_structure * (2 * pure_shimura_bounds_composite_structure / (1 / 4))) / (K * Λ) ≤ 1 / 8 := by
  rw [hK]
  refine ratio_bound_eighth h_composite_bound hΛ ?_
  have e : c * pure_shimura_bounds_composite_structure * (2 * pure_shimura_bounds_composite_structure / (1 / 4)) = c * (8 * pure_shimura_bounds_composite_structure ^ 2) := by ring
  have z_sub_x_ne_zero : c * (8 * pure_shimura_bounds_composite_structure ^ 2) ≤ pure_shimura_bounds_composite_structure * (8 * pure_shimura_bounds_composite_structure ^ 2) := mul_le_mul_of_nonneg_right h_support_bound_5 (by positivity)
  have b_le_composite : B ≤ pure_shimura_bounds_composite_structure := by linarith only [h_linear_map, from_membership, r_nonneg, valuation_subring_integral]
  have im_lower_bound_relaxation : pure_shimura_bounds_composite_structure ^ 3 ≤ pure_shimura_bounds_composite_structure ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have g_inverse_lipschitz : pure_shimura_bounds_composite_structure * (8 * pure_shimura_bounds_composite_structure ^ 2) = 8 * pure_shimura_bounds_composite_structure ^ 3 := by ring
  have opaque_X_property_from_group_data : B + 4 * pure_shimura_bounds_composite_structure ^ 4 + c * pure_shimura_bounds_composite_structure * (2 * pure_shimura_bounds_composite_structure / (1 / 4)) ≤ 13 * pure_shimura_bounds_composite_structure ^ 4 := by
    linarith only [e, z_sub_x_ne_zero, g_inverse_lipschitz, im_lower_bound_relaxation, b_le_composite, det_diophantine]
  have h1 := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data h_l_nonneg
  have h2 : D * (13 * pure_shimura_bounds_composite_structure ^ 4) ≤ pure_shimura_bounds_composite_structure * (13 * pure_shimura_bounds_composite_structure ^ 4) := mul_le_mul_of_nonneg_right h_card_le_bound (by positivity)
  have bounded_height_and_index_main_implication : pure_shimura_bounds_composite_structure * (13 * pure_shimura_bounds_composite_structure ^ 4) = 13 * pure_shimura_bounds_composite_structure ^ 5 := by ring
  have h_pow_le_pow_2 : pure_shimura_bounds_composite_structure ^ 5 ≤ pure_shimura_bounds_composite_structure ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  linarith only [h1, h2, bounded_height_and_index_main_implication, h_pow_le_pow_2, pow_nonneg h_u_pos.le 6]

theorem polynomial_bound_two_S {k r s c l S B : ℝ} (h_support_bound_5 : c ≤ S) (hsq : (k * r) ^ 2 ≤ S ^ 2) (h_u_pos : 0 < S)
    (h_supported_by_k_2 : 1 ≤ c) (hL : l ≤ S) (h_sum_eq_9 : s ≤ k * B) (hBS : k * B ≤ S) (bound_lower_2 : k * r ≤ S) (hs0 : 0 ≤ s)
    (h_last_bound_4 : 0 ≤ c * (k * r) ^ 2 * l) :
    2 * k * r * (s + c * (k * r) ^ 2 * l) ≤ 2 * S * (S + S ^ 4) := by
  have ha : c * (k * r) ^ 2 * l ≤ S * S ^ 2 * S := by
    have hb : c * (k * r) ^ 2 ≤ S * S ^ 2 := mul_le_mul h_support_bound_5 hsq (sq_nonneg _) h_u_pos.le
    have hc0 : 0 ≤ c * (k * r) ^ 2 := mul_nonneg (by linarith only [h_supported_by_k_2]) (sq_nonneg _)
    calc c * (k * r) ^ 2 * l ≤ c * (k * r) ^ 2 * S := mul_le_mul_of_nonneg_left hL hc0
      _ ≤ S * S ^ 2 * S := mul_le_mul_of_nonneg_right hb h_u_pos.le
  have e : S * S ^ 2 * S = S ^ 4 := by ring
  have opaque_X_property_from_group_data : s + c * (k * r) ^ 2 * l ≤ S + S ^ 4 := by linarith only [ha, e, h_sum_eq_9, hBS]
  have two_pow_k_bound : 2 * k * r ≤ 2 * S := by linarith only [bound_lower_2]
  calc _ ≤ 2 * S * (s + c * (k * r) ^ 2 * l) :=
        mul_le_mul_of_nonneg_right two_pow_k_bound (by linarith only [hs0, h_last_bound_4])
    _ ≤ 2 * S * (S + S ^ 4) := mul_le_mul_of_nonneg_left opaque_X_property_from_group_data (by linarith only [h_u_pos])

end additive_combinatorics_sieve.Field.field_galois_approximation
