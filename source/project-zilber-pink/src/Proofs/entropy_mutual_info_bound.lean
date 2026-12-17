module
public import Proofs.field_element_construction
public import Proofs.sieve_quality_invariants
public import Proofs.sc_nonneg_modular_lift
public import Proofs.entropy_sqrt_inequalities

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace additive_combinatorics_sieve.Field.entropy_and_mutual_information_bounds

theorem bin_entropy_leq_sqrt {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := additive_combinatorics_sieve.log_reciprocal_upper_bound_by_sqrt h0
  have hb := additive_combinatorics_sieve.one_minus_x_log_reciprocal_bound (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem upper_bound_entropy_and_mutual_information_bounds {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ u ^ 4)
    (h_prod_ne_zero : x * T ≤ u ^ 2) : additive_combinatorics_sieve.mutual_info_fano_fintype x T ≤ 2 * u := by
  unfold additive_combinatorics_sieve.mutual_info_fano_fintype
  have hb := bin_entropy_leq_sqrt h0 h12
  have hsx : √x ≤ u ^ 2 := by
    rw [show u ^ 2 = √((u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 2 * u = √((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

end additive_combinatorics_sieve.Field.entropy_and_mutual_information_bounds

namespace additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem parameter_constraints_modular_lift_approximations.monotone_in_c_recursive_approximation {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {G : field_data_structure_field_valuation_galois (w.ext_galois_basis 1) w.supported_by_K_only} {c c' : ℕ} (hcc : c ≤ c') {sc : sieve_parameter_context}
    {g : Parameters} {p₀ : transcendental_witness L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.parameter_constraints_modular_lift_approximations w c' sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    G.parameter_constraints_modular_lift_approximations w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ := by
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have house_pow_le_pow_house : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ analytic_approx_3 hcc
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h.jacobian_u_bound_exp.1.2.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := by nlinarith
  have c_power_form : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ beta_in_t hcc
  exact { h with
    jacobian_u_bound_exp := ⟨additive_combinatorics_sieve.parameter_constraints_main_result_estimates.mono hcc h.jacobian_u_bound_exp.1, additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.scaled_approximation_condition_field_sieve_construction.property_downward_in_c w h.jacobian_u_bound_exp.2 analytic_approx_3 hcc⟩
    tendsto_bound := le_trans house_pow_le_pow_house h.tendsto_bound
    cubic_bound_inequality_3 := le_trans (mul_le_mul_of_nonneg_left c_power_form (pow_nonneg sc.sc_Y_nonneg_additive_combinatorics_sieve _)) h.cubic_bound_inequality_3 }

end additive_combinatorics_sieve.Field.field_data_structure_field_valuation_galois
