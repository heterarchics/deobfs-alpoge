module
public import Proofs.sieve_truncation_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem sieve_parameter_context.sc_Y_nonneg_additive_combinatorics_sieve (sc : sieve_parameter_context) : 0 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [h0, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h2 := (sc.scaled_component_has P hP).2
  have h3 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  linarith

namespace modular_data_structure

theorem parameter_constraints_modular_lift_approximations.mono {L : modular_data_structure} {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context} {g : Parameters} {Lp : ℕ} {t : flat_sequence g Lp}
    {G₀ e₀ ε₀ : ℝ} (h : L.parameter_constraints_modular_lift_approximations c' sc g t G₀ e₀ ε₀) : L.parameter_constraints_modular_lift_approximations c sc g t G₀ e₀ ε₀ := by
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have house_pow_le_pow_house : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ analytic_approx_3 hcc
  obtain ⟨⟨he, hτ⟩, hK, exp_nilpotent_intertiner, hβ, hlo, hΛ, hfl, volume_real_thin_eq, hY⟩ := h.jacobian_u_bound_exp
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) hβ
  have beta_in_t : 1 ≤ g.β * sc.T := by nlinarith
  have c_power_form : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ beta_in_t hcc
  have hinv : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) house_pow_le_pow_house
  refine { h with
    jacobian_u_bound_exp := ⟨⟨le_trans he hinv, hτ⟩, hK, exp_nilpotent_intertiner, le_trans house_pow_le_pow_house hβ, le_trans c_power_form hlo, le_trans c_power_form hΛ, hfl,
      ?_, hY⟩
    tendsto_bound := le_trans house_pow_le_pow_house h.tendsto_bound
    cubic_bound_inequality_3 := le_trans (mul_le_mul_of_nonneg_left c_power_form (pow_nonneg sc.sc_Y_nonneg_additive_combinatorics_sieve _)) h.cubic_bound_inequality_3 }
  intro P hP
  obtain ⟨h1, h2⟩ := volume_real_thin_eq P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have h0 : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end modular_data_structure
end additive_combinatorics_sieve
