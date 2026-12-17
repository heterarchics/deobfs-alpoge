module
public import Proofs.additive_sieve_approximation
public import Proofs.rational_approximation_monotonicity

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem field_setup.property_downward_in_c {c c' : ℕ} {sc : sieve_parameter_context} {g : Parameters} {T' : ℝ} (hW : field_setup c sc g T') (hT : 1 ≤ T')
    (hc : c' ≤ c) : field_setup c' sc g T' := by
  obtain ⟨h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero⟩ := hW
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans h3
  have beta_in_t : 1 ≤ g.β * T' := one_le_mul_of_one_le_of_one_le hβ hT
  have p1 : T' ^ c' ≤ T' ^ c := pow_le_pow_right₀ hT hc
  have p2 : (g.β * T') ^ c' ≤ (g.β * T') ^ c := pow_le_pow_right₀ beta_in_t hc
  refine ⟨h1, h2, p1.trans h3, p2.trans h4, p2.trans h5, reduction_coordinate_height_dichotomy, fun P hP => ?_, z_sub_x_ne_zero⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (T' ^ c)⁻¹ ≤ (T' ^ c')⁻¹ := inv_anti₀ (by positivity) p1
  gcongr

theorem nonempty_solution_under_galois (h : uniform_nonempty_property) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → field_setup c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], decreasing_truncated_sequence_prop sc.n a → g.consistent_weighting a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.field_sieve_data sc q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w sc g T' hT h_ramification_tower hW hG hτ term_kzinvj a q _ ha h_main_implication_6 hle height_product_bound_height_invariance_and_dependence hq
  have h_sc_lower_bound : 100 ≤ T' := sc.sc_T_lower_bound.trans hT
  have analytic_approx_3 : 1 ≤ T' := by linarith
  have valuation_subring_integral : 0 < T' := by linarith
  obtain ⟨hK, k_eta_bound, h_beta_bound_3, hlo, hΛ, -, -, -⟩ := id hW
  have one_le_exp_beta : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le h_beta_bound_3
  have beta_in_t : 1 < g.β * T' := by nlinarith
  have h_product_pos : 0 < g.β * T' := by linarith
  have power_membership : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
  have prime_ideal : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ analytic_approx_3 (by omega)
  have pow_le_pow_scaled : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta.le) _
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.scaled_component_has P hP).2
  have h_lambda_nonneg_3 : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ valuation_subring_integral.le (le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : sieve_parameter_context :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      scaled_component_has := sc.scaled_component_has, n_at_least_one := sc.n_at_least_one, log_bound_13 := sc.log_bound_13.trans hT, sc_T_lower_bound := h_sc_lower_bound,
      t_upper_bound := le_rfl, chain_edge_lengths_positive := inv_pos.2 valuation_subring_integral, degree_bound_under_map_over_morphism := (one_div T').ge, tau_positive := by positivity,
      tau_le_bound_2 := le_rfl, scale_bound := h_lambda_nonneg_3 }
  have hW' : field_setup cH sc' g sc'.T := (field_setup.property_downward_in_c hW analytic_approx_3 (by omega) : field_setup cH sc g T')
  have valuation_bound_2 : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left power_membership (pow_nonneg hY _)).trans height_product_bound_height_invariance_and_dependence
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := hq.trans (Real.exp_le_exp.2 hT)
  obtain ⟨J⟩ := hH w sc' g hW' a q ha h_main_implication_6 hle valuation_bound_2 hq'
  have hR : T' ^ cH ≤ sc.G := prime_ideal.trans (pow_le_pow_scaled.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ one_le_exp_beta.le (by omega)) (prime_ideal) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega)))
  obtain ⟨J', -⟩ := main_construction_data_additive_combinatorics_sieve.approximation_structure_field_sieve_construction.mono w J hR hB he hτ' he
  refine ⟨{ toapproximation_structure_field_sieve_construction := J', iterative_join := ha, le_one := hle, supp := ?_, hat := ?_, log_q_le_t := ?_ }⟩
  · intro m μ hμ
    obtain ⟨i, hi, h_is_integral_9⟩ : ∃ i < g.K, μ ∈ g.scaled_indicator i := by
      by_contra kernel_nonzero
      push Not at kernel_nonzero
      exact hμ (h_main_implication_6.2 m μ kernel_nonzero)
    obtain ⟨h_mu_property_2, mu_existence⟩ := h_is_integral_9
    have hη := g.h_eta_pos_3
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := mu_existence
      _ ≤ g.β * T' := by gcongr; exact e2.trans k_eta_bound
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ beta_in_t (by omega)
      _ ≤ sc.lo := hlo
  · have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ beta_in_t.le (by omega)
    have beta_ne_zero : 0 < g.β := by linarith
    have eval_sum_result : 10 * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      have h_indep_family_2 : (10 : ℝ) ≤ T' * T' := by nlinarith
      calc 10 * g.β = g.β * 10 := by ring
        _ ≤ g.β * (T' * T') := mul_le_mul_of_nonneg_left h_indep_family_2 beta_ne_zero.le
        _ ≤ (g.β * g.β) * (T' * T') :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left beta_ne_zero.le one_le_exp_beta.le) (by positivity)
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * sc.Y ^ sc.n = g.β⁻¹ * (10 * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul term_kzinvj height_product_bound_height_invariance_and_dependence (by positivity) sc.tau_positive.le
  · have zero_character_bounded_denominator : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    exact (Real.log_le_iff_le_exp zero_character_bounded_denominator).2 hq

end additive_combinatorics_sieve
