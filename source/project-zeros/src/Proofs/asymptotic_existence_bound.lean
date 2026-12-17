module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.covering_symmetric_decomposition
public import Proofs.sieve_threshold_existence
public import Proofs.additive_sieve_properties
public import Proofs.good_exponent_existence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem main_asympotic_existence (hTS : pairing_pattern_structure.main_complexity_bound_statement) (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), main_hypothesis_bundle_main_sieve_estimate c₀ sc g →
    integral_section_main c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → zmod_equidistribution_main.sieve_condition sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.pairing_map i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →

      sc.ω.weight_exception_sum_bound (Θ ^ (-(A : ℝ))) fun P =>
        approx_pair_shift_probabilistic_independence_bounds_2 (Θ ^ (-(A : ℝ))) (build_cone_element_from_a (w := w) sc.n (truncation_cone_approximation.index_shift_operator r k (truncation_cone_approximation.shifted_threshold_coefficient r (r - k) k (weighted_sum_over_partition g f))) P)
          (build_W_prime_M_F_from_E sc.n ϖ r 0 g f P) := by
  obtain ⟨conditional_weight_function, hP⟩ := symmetric_covering_existence.main_theorem_with_symmetric_setup hTS h_diff_implies_strict
  obtain ⟨c_in_o, hO⟩ := order_main_existence.order hTS h_diff_implies_strict
  refine ⟨max conditional_weight_function c_in_o, fun ce hce A => ?_⟩
  obtain ⟨A', ce_bound_exists, h_comap_bound⟩ := hO ce ((le_max_right _ _).trans hce) A
  obtain ⟨C, h_comm_result, hP'⟩ := hP ce ((le_max_left _ _).trans hce) A'
  refine ⟨C, max h_comm_result ce_bound_exists, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn r_le_theta lam_ge_hundred h_third_3 h_sep hβ hη ϖ i₀ hC hK hϖ f hf ht
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ beta_in_t).trans hG
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have threshold_max_approximation_framework : ∀ c' : ℕ, c' ≤ max h_comm_result ce_bound_exists → integral_section_main c' sc g sc.T := fun c' hc => integral_section_main.property_downward_in_c hW analytic_approx hc
  have mG : ∀ c' : ℕ, c' ≤ max h_comm_result ce_bound_exists → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc =>
    (pow_le_pow_right₀ beta_in_t hc).trans hG
  have h_lambda_in_adjoin : ∀ c' : ℕ, c' ≤ max h_comm_result ce_bound_exists → sc.G ^ c' ≤ sc.ω.Λ := fun c' hc =>
    (pow_le_pow_right₀ wronskian_valuation_bounds_2 hc).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ max h_comm_result ce_bound_exists → Θ ^ c' ≤ sc.T := fun c' hc =>
    (pow_le_pow_right₀ h_defect_lower_bound hc).trans h_third_3
  have h_t_2 := hP' w sc g (main_hypothesis_bundle_main_sieve_estimate.mono (le_max_left _ _) hR) (threshold_max_approximation_framework _ (le_max_left _ _)) (mG _ (le_max_left _ _)) hT
    (h_lambda_in_adjoin _ (le_max_left _ _)) he Θ r k h1 hk hrn r_le_theta lam_ge_hundred (mΘ _ (le_max_left _ _)) h_sep hβ hη ϖ i₀ hC hK hϖ f hf ht
  exact h_comap_bound w sc g (main_hypothesis_bundle_main_sieve_estimate.mono (le_max_right _ _) hR) (threshold_max_approximation_framework _ (le_max_right _ _)) (mG _ (le_max_right _ _)) hT
    (h_lambda_in_adjoin _ (le_max_right _ _)) he Θ r k h1 hk hrn r_le_theta lam_ge_hundred (mΘ _ (le_max_right _ _)) h_sep hβ hη ϖ i₀ hK hϖ f hf ht h_t_2

end spectral_character_approximation.normalization_structure
