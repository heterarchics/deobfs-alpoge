import Proofs.flat_solution_system

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski Module IsDedekindDomain

theorem flat_condition_theorem : flat_condition_c := by
  intro hFE analytic_bound h_one_le_prod F _ _ ι κ Φ Ψ _ n k c hn hΦ
  obtain ⟨Δ, h_ne_zero_right, h_discriminant_3, h_split_bound, h_bound_82⟩ := hFE F n hn
  have h_small_component : 40 ≤ c.θ := h_bound_82.trans c.size.1
  have h_theta_le_bound : 4 * (log_house Δ + Real.log (3 * approximation_constant F)) ≤ c.θ := h_split_bound.trans c.size.1
  obtain ⟨y, hy, log_height_bound, h_sieve_weight, h_cast_nonneg_3, h_remaining_31, h_infinite_place_2⟩ := analytic_bound F ι κ Φ Ψ n k c Δ hΦ h_ne_zero_right h_theta_le_bound h_small_component
  have gauss_valuation_on_polynomials : ∏ g, aeval c.z (c.Λ g) ∣ ∑ f, y f * aeval c.z (c.Λ f) :=
    Finset.dvd_sum fun f _ => dvd_mul_of_dvd_left ((dvd_mul_left _ _).trans (hy f)) _
  obtain ⟨U, M, h_bound_49, omega1_relation, h_delta_dvd_u, h_extra_77, hM, h_approximation_bound_2, h_ideal_factor, h_a0_bound, h_result_21⟩ :=
    h_one_le_prod F ι κ Φ Ψ n k c Δ _ h_ne_zero_right h_cast_nonneg_3 h_theta_le_bound gauss_valuation_on_polynomials
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso
      have hcard : Fintype.card Φ = 0 := Nat.le_zero.mp (h0 ▸ hΦ)
      haveI : IsEmpty Φ := Fintype.card_eq_zero_iff.mp hcard
      exact h_cast_nonneg_3 (by simp)
    · exact h0
  have k_at_least_three : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hk)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have sieve_nonzero_cond := c.distance_p1X_2L
  refine ⟨⟨Δ, y, U, M, ⟨h_ne_zero_right, h_bound_49, omega1_relation, h_cast_nonneg_3⟩, ⟨h_discriminant_3, h_delta_dvd_u, h_extra_77, fun f => (dvd_mul_right _ _).trans (hy f)⟩,
    ⟨h_split_bound, h_small_component, hM, ?_, h_remaining_31⟩, log_height_bound, h_sieve_weight, ⟨h_approximation_bound_2, ?_⟩, h_result_21⟩⟩
  · have h1 : c.θ ≤ (k : ℝ) ^ 3 * c.θ := le_mul_of_one_le_left (by linarith) k_at_least_three
    nlinarith
  · have h2 : finrank ℚ F * ((10 * (k : ℝ) ^ 3 + 3) * c.θ) ≤ finrank ℚ F * cone_height U := by
      have h3 : 0 ≤ (finrank ℚ F : ℝ) * (c.θ - 2) := mul_nonneg hd.le (by linarith)
      nlinarith
    exact le_of_mul_le_mul_left h2 hd

end bounded_height_framework.Flat
