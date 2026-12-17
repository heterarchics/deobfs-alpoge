import Proofs.sieve_structured_set
import Proofs.main_existence_estimates
import Proofs.growth_bound_transfer
import Proofs.sieve_weight_construction
import Proofs.gaussian_moment_pi_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant bounded_height_framework.E

theorem structured_set_existence_from_sieve_decomposition (e_le_c : sieve_decomposition_statement) :
    structured_set_existence_statement := by
  intro A d n J t 𝔖 hn hT hK nonvanishing_log_representation h𝔖 nonvanishing_log
  have hc := bounded_height_framework.E.gaussian_moment_pi_bound.divisibility_at_2000 d
  have hB := power_of_two_bounds_2.growth_bound_instance hT hK (power_of_two_bounds_2.log_J_le_t_from_growth hn hT hK nonvanishing_log_representation)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have house_pow_le_pow_house : ∀ k ≤ main_result_estimates.exponent_bound_formula_main_result_estimates n * 530, t ^ k ≤ J :=
      fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := main_result_estimates.main_existence_theorem_main_result_estimates @main_result_estimates.sizes_instance d hc n J t
      (Q := fun p _ _ _ 𝒥 => good_covering_condition_algebraic_number_theory_minkowski (p := p) 𝒥)
    (fun p η Λ => e_le_c p (A.res p) n η Λ hn) hn hT hK nonvanishing_log_representation
  have hη : 3 * diophantine_sieve_construction.inv_sq t < 1 - 1 / 2 := by
    have : diophantine_sieve_construction.inv_sq t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, good_set_exists, hζ⟩ := main_sieve_construction_algebraic_number_theory_minkowski (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.b_lower_bound; omega) (by linarith) hη (house_pow_le_pow_house _ (by unfold main_result_estimates.exponent_bound_formula_main_result_estimates; omega))
    (by linarith [hB.U36_one_plus_U_bound]) hlifts
  let W : diophantine_sieve_construction.sieve_data_bundle d n :=
    ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', good_set_exists, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, h_log_house_bound_2, hc₀, -, hζ', -, hκ', is_homogeneous⟩ :=
    weight_construction_existence (bounded_height_framework.E.sieve_data_bundle.approximation_transfer_3.prime_approx_conditional_power_inequality_approximation bounded_height_framework.E.sieve_data_bundle.approximation_transfer_3.power_inequality_for_large_J)
      (diophantine_sieve_construction.sieve_data_bundle.is_sieve_inequality_chain_bounds diophantine_sieve_construction.sieve_data_bundle.approximation_existence_property_sieve_inequality_chain_bounds)
      (diophantine_sieve_construction.sieve_data_bundle.hypothesis_implies_zeta_bound_result bounded_height_framework.E.sieve_data_bundle.main_result_31)
      diophantine_sieve_construction.sieve_data_bundle.zeta_multiplicative_and_continuity_property_sieve_inequality_chain_bounds diophantine_sieve_construction.sieve_data_bundle.eta_inequality_chain_bound.inequality_chain_bound_holds W 𝔖 h𝔖 nonvanishing_log
  refine ⟨S, hnum, by rw [hc₀]; exact hB, h_log_house_bound_2, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.shift_join P hP
  rw [hζ', hκ', is_homogeneous]
  exact (hζ P hlo hhi).2

theorem sieve_implies_structured_set_unconditional : sieve_implies_structured_set := structured_set_existence_from_sieve_decomposition

end bounded_height_framework.algebraic_number_theory_minkowski
