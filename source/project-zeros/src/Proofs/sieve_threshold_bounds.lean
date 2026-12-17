module
public import Proofs.sieve_weighted_measure
public import Proofs.zmod_sieve_equidistribution
public import Proofs.sieve_weight_fiber_bounds

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.normalization_structure.cone_construction_equidistribution.scale_parameter_inequalities

open additive_combinatorics_sieve

theorem T_squared_le_beta {c₀ : ℕ} {sc : sieve_parameter_context} {g : Parameters} (parameter_constraints_main : main_hypothesis_bundle_main_sieve_estimate c₀ sc g) : sc.T ^ 2 ≤ g.β := by
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have hx0 : 0 ≤ sc.e / sc.T := div_nonneg sc.chain_edge_lengths_positive.le valuation_subring_integral.le
  have hx : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    calc sc.e / sc.T ≤ (1 / sc.T) / sc.T := by gcongr; exact sc.linear_log_cubic_bound
      _ = 1 / sc.T ^ 2 := by ring
  have hx1 : 1 / sc.T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sc.sc_T_lower_bound]
  have h4 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 2 :=
    calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
          pow_le_pow_of_le_one hx0 (hx.trans hx1) (by norm_num)
      _ = sc.e / sc.T := pow_one _
      _ ≤ 1 / sc.T ^ 2 := hx
  have hinv : g.β⁻¹ ≤ (sc.T ^ 2)⁻¹ :=
    (parameter_constraints_main.1.2.trans (sc.tau_le_bound_2.trans h4)).trans_eq (one_div _)
  exact (inv_le_inv₀ g.beta_pos_x (by positivity)).1 hinv

theorem monotone_in_T {c₀ c c' : ℕ} {sc : sieve_parameter_context} {g : Parameters} (hcc : c' ≤ c) (parameter_constraints_main : main_hypothesis_bundle_main_sieve_estimate c₀ sc g)
    (hT : zmod_equidistribution_main.sieve_condition sc) (hW : integral_section_main c sc g sc.T) (hG : (g.β * sc.T) ^ c ≤ sc.G) (hΛ : sc.G ^ c ≤ sc.ω.Λ) :
    integral_section_main c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ sc.G ^ c' ≤ sc.ω.Λ := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) (T_squared_le_beta parameter_constraints_main)
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have wronskian_valuation_bounds_2 : 1 ≤ sc.G := analytic_approx.trans sc.t_upper_bound
  exact ⟨spectral_character_approximation.normalization_structure.galois_compositum_lift.sieve_weight_fiber_structure.downward_closing hcc hW, (pow_le_pow_right₀ beta_in_t hcc).trans hG,
    (pow_le_pow_right₀ wronskian_valuation_bounds_2 hcc).trans hΛ⟩

theorem T_le_varpi_le_G {c₀ : ℕ} {sc : sieve_parameter_context} {g : Parameters} (parameter_constraints_main : main_hypothesis_bundle_main_sieve_estimate c₀ sc g) (hT : zmod_equidistribution_main.sieve_condition sc) {ϖ : ℝ≥0}
    {i₀ R : ℕ} (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R)
    (h_smul_collinear : (R : ℝ) ≤ sc.G ^ 3) : sc.T ≤ ϖ ∧ (ϖ : ℝ) ≤ sc.G := by
  have hβ := T_squared_le_beta parameter_constraints_main
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have exp_nilpotent_intertiner : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_4.le)
  have h_min_spec : 0 < sc.G := by linarith [sc.t_upper_bound]
  constructor
  · rw [hϖ]
    have h1 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.beta_pos_x.le exp_nilpotent_intertiner
    have h2 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
    linarith
  · have h : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := (hR.trans h_smul_collinear).trans_eq (by ring)
    exact le_of_mul_le_mul_right h (by positivity)

theorem T_le_exp_Theta {c₀ : ℕ} {sc : sieve_parameter_context} {g : Parameters} (parameter_constraints_main : main_hypothesis_bundle_main_sieve_estimate c₀ sc g) (hT : zmod_equidistribution_main.sieve_condition sc) {Θ : ℝ}
    (beta_in_t : Real.log (g.β * sc.T) ≤ Θ) : sc.T ≤ Real.exp Θ := by
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ analytic_approx) (T_squared_le_beta parameter_constraints_main)
  have hpos : 0 < g.β * sc.T := mul_pos g.beta_pos_x (by linarith)
  have h := (Real.log_le_iff_le_exp hpos).1 beta_in_t
  have h' : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) one_le_exp_beta
  linarith

end spectral_character_approximation.normalization_structure.cone_construction_equidistribution.scale_parameter_inequalities

end
