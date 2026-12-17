import Proofs.fiber_approximation_estimates
import Proofs.diophantine_approximation_bounds_8
import Proofs.sieve_sequence_construction
import Proofs.weight_construction_bounds
import Proofs.gaussian_moment_pi_bound

namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant bounded_height_framework.E

theorem conditional_result_4 (e_le_c : covering_system_property_algebraic_number_theory_minkowski) :
    sieving_existence_algebraic_number_theory_minkowski := by
  intro A d n J t 𝔖 hn hT hK nonvanishing_log_representation h𝔖 nonvanishing_log
  have hc := bounded_height_framework.E.gaussian_moment_pi_bound.divisibility_at_2000 d
  have hB := power_of_two_bounds.diophantine_approximation_bound_from_growth hT hK (power_of_two_bounds.log_J_le_t_bound_power_of_two_bounds_2 hn hT hK nonvanishing_log_representation)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.t_lower_bound.2.1, Nat.cast_nonneg (α := ℝ) n]
  have house_pow_le_pow_house : ∀ k ≤ main_result_estimates.exponent_bound_formula_main_result_estimates n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := main_result_estimates.main_sieve_conclusion_main_result_estimates @main_result_estimates.inductive_fibre_approximation_main_result_estimates_3 d hc n J t (Q := fun p _ _ _ 𝒥 => main_approximation_property_algebraic_number_theory_minkowski_2 (p := p) 𝒥)
    (fun p η Λ => e_le_c p (A.res p) n η Λ hn) hn hT hK nonvanishing_log_representation
  have hη : 3 * diophantine_sieve_construction.inv_sq t < 1 - 1 / 2 := by
    have : diophantine_sieve_construction.inv_sq t ≤ (20 : ℝ)⁻¹ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, good_set_exists, hζ⟩ := main_sieve_construction_algebraic_number_theory_minkowski (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.b_lower_bound; omega) (by linarith) hη (house_pow_le_pow_house _ (by unfold main_result_estimates.exponent_bound_formula_main_result_estimates; omega))
    (by linarith [hB.U36_one_plus_U_bound]) hlifts
  let W : diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve d n :=
    ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', good_set_exists, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, h_log_house_bound_6, hc₀, -, hζ', -, hκ', is_homogeneous_2⟩ :=
    weight_construction_existence (bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.polynomial_function_family.prime_approx_conditional_power_inequality_approximation bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.polynomial_function_family.power_inequality_prop_power_inequality_approximation)
      (diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.ghost_component_equality diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.approximation_existence_result)
      (diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.multilinear_bound_implies_zeta_bound bounded_height_framework.E.main_construction_data_additive_combinatorics_sieve.multilinear_sum_bound_holds)
      diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.zeta_multiplicative_continuity_property diophantine_sieve_construction.main_construction_data_additive_combinatorics_sieve.sum_index_type.inequality_chain_bound_smooth_number_sieve_bounds W 𝔖 h𝔖 nonvanishing_log
  refine ⟨S, hnum, by rw [hc₀]; exact hB, h_log_house_bound_6, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.holds_for_small_eta P hP
  rw [hζ', hκ', is_homogeneous_2]
  exact (hζ P hlo hhi).2

theorem covering_system_implies_sieving_existence : implication_covering_to_sieving := conditional_result_4

end bounded_height_framework.algebraic_number_theory_minkowski
