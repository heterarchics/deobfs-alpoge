module
public import Proofs.coprime_factorization_bounds

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem real_inequality_chain : real_inequality_chain_diophantine_approximation_bounds_3 := by
  intro d K e t₀ k κ β η s L M lie_subalgebra_from_embedding G contrapositive_vanishing_witt_vector hs h_witt_vector_2 h_vanishing h_theta_bound_9 hL h_vanishing_condition hM ht₀ h_intro_65 hlu hG hκ
  have k_plus_e_pos : (0 : ℝ) < (K : ℝ) + e := by exact_mod_cast contrapositive_vanishing_witt_vector
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have ht : (3 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have valuation_subring_integral_2 : (0 : ℝ) ≤ (t₀ : ℝ) - 2 := by linarith
  have h_mul_eq_one : ((K : ℝ) + e) * s = 1 := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have k_eta_bound : (K : ℝ) * η ≤ 1 / 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h_theta_bound_9 hK0, mul_nonneg he0 hs0]
  have sieve_nonzero_cond : 0 ≤ -((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
      ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k := by
    nlinarith [mul_nonneg valuation_subring_integral_2 (mul_nonneg hs0 moller_character_formula), sub_nonneg.2 hM, mul_nonneg valuation_subring_integral_2 (sub_nonneg.2 h_vanishing)]
  have coeff_single_eq_one : (1 + s) * ((K : ℝ) + e) * L = ((K : ℝ) + e + 1) * L := by linear_combination L * h_mul_eq_one
  have h_scaled_bound_14 : (K : ℝ) * ((1 - η) * L) ≤ K * lie_subalgebra_from_embedding := mul_le_mul_of_nonneg_left hlu hK0
  have hG' : ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L) ≤ ((t₀ : ℝ) - 2) * G :=
    mul_le_mul_of_nonneg_left hG valuation_subring_integral_2
  have key : (K : ℝ) * lie_subalgebra_from_embedding + ((t₀ : ℝ) - 2) * G - ((1 + s) * ((K : ℝ) + e) * L -
      ((t₀ : ℝ) - 1) * ((1 + s) * d - M) * L + 4 * ((d : ℝ) + 2) * L / k) =
      L * (-((K : ℝ) * η) - e - 1 + ((t₀ : ℝ) - 1) * ((1 + s) * d - M) + ((t₀ : ℝ) - 2) * (M - d) +
        ((t₀ : ℝ) - 2) * (β / 2 - η) + κ * ((t₀ : ℝ) - 2) - 4 * ((d : ℝ) + 2) / k) +
      ((K : ℝ) * lie_subalgebra_from_embedding - K * ((1 - η) * L)) + (((t₀ : ℝ) - 2) * G - ((t₀ : ℝ) - 2) * ((M - η - (d - κ) + β / 2) * L)) +
      (((K : ℝ) + e + 1) * L - (1 + s) * ((K : ℝ) + e) * L) := by
    ring
  nlinarith [mul_nonneg hL sieve_nonzero_cond]

end bounded_height_framework.diophantine_approximation_bounds_2
