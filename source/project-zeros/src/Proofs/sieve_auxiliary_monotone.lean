module

public import Proofs.zmod_tuple_bijections
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

theorem filter_condition_structure.mono {c c' : ℕ} {sc : sieve_parameter_context} {g : Parameters} (h : filter_condition_structure c sc g) (hc : c' ≤ c) : filter_condition_structure c' sc g := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  have hβ : 1 ≤ g.β := le_trans h1 h.beta_T_bounds.2.2.2.1
  have beta_in_t : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hG : (1 : ℝ) ≤ sc.G := le_trans hT sc.t_upper_bound
  exact ⟨main_hypothesis_bundle_main_sieve_estimate.mono hc h.beta_T_bounds, le_trans (pow_le_pow_right₀ beta_in_t hc) h.lambda_at_least_100,
    le_trans (pow_le_pow_right₀ hG hc) h.scale_bound, h.main_hypothesis_implies_conclusion_main_hypothesis_bundle⟩

theorem power_bound_monotone_sieve_constructions {C C' c c' r : ℕ} {ε : ℝ} (sc : sieve_parameter_context) (hε : 0 < ε) (hC : C' ≤ C) (hc : c' ≤ c) :
    ((C' : ℝ) / ε) ^ r * sc.T ^ c' ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have intro_hypothesis_4 : (C' : ℝ) / ε ≤ C / ε := div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le
  have h0 : (0 : ℝ) ≤ C' / ε := div_nonneg (Nat.cast_nonneg _) hε.le
  exact mul_le_mul (pow_le_pow_left₀ h0 intro_hypothesis_4 r) (pow_le_pow_right₀ hT hc) (by positivity)
    (pow_nonneg (h0.trans intro_hypothesis_4) r)

theorem nnreal_power_monotone (ϖ : ℝ≥0) {Θ : ℝ} (hΘ : 1 ≤ Θ) {a b : ℕ} (hab : a ≤ b) :
    (ϖ : ℝ) * Θ ^ a ≤ ϖ * Θ ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ hab) ϖ.coe_nonneg

theorem sieve_T_power_monotone (sc : sieve_parameter_context) {pairwise_ord_bounded : ℝ} (hR : 0 ≤ pairwise_ord_bounded) {a b : ℕ} (hab : a ≤ b) :
    pairwise_ord_bounded * sc.T ^ a ≤ pairwise_ord_bounded * sc.T ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.sc_T_lower_bound]) hab) hR

theorem lifting_structure_weighted_triple_approximation.mono {C c C' c' : ℕ} {sc : sieve_parameter_context} {g : Parameters} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl uniform_zero_bound : ℕ} (h : lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound) (hC : C' ≤ C) (hc : c' ≤ c) :
    lifting_structure_weighted_triple_approximation C' c' sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound := by
  have hΘ : (1 : ℝ) ≤ Θ := by linarith [h.hundred_le_Theta]
  refine { h with constant_poly_size_bound := ?_, theta_power_le_threshold := ?_, n_at_least_eight := ?_ }
  · exact le_trans (by exact_mod_cast hC) h.constant_poly_size_bound
  · exact le_trans (pow_le_pow_right₀ hΘ hc) h.theta_power_le_threshold
  · exact le_trans (power_bound_monotone_sieve_constructions sc h.ε_pos hC hc) h.n_at_least_eight

theorem sc9_nonneg (sc : sieve_parameter_context) (k : ℕ) : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc k :=
  Real.rpow_nonneg (by linarith [sc.sc_T_lower_bound]) _

theorem sc9_le_one (sc : sieve_parameter_context) (k : ℕ) : zmod_equidistribution_main.sieve_decay_power sc k ≤ 1 := by
  have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.sc_T_lower_bound]) (by linarith)

theorem sieve_auxiliary_monotone_in_k (sc : sieve_parameter_context) (k : ℕ) : zmod_equidistribution_main.sieve_decay_power sc k ≤ zmod_equidistribution_main.sieve_decay_power sc (k + 1) := by
  unfold zmod_equidistribution_main.sieve_decay_power
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.sc_T_lower_bound])
  have h0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  rw [pow_succ]
  nlinarith

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} in
theorem Le.monotone_first {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : approximation_data_field_sieve_construction w Γ} {y : approximation_data_field_sieve_construction w Δ}
    {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X h_mul_le_16 => (h.2 A X h_mul_le_16).trans hδ⟩

theorem filter_condition_structure.beta_times_T_lower_bound {c : ℕ} {sc : sieve_parameter_context} {g : Parameters} (h : filter_condition_structure c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  exact one_le_mul_of_one_le_of_one_le (le_trans h1 h.beta_T_bounds.2.2.2.1) hT

theorem modulus_growth_condition_sieve_constructions.mono {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : modulus_growth_condition_sieve_constructions K Q) (hK : K' ≤ K) :
    modulus_growth_condition_sieve_constructions K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem pow_le_of_le_pow (sc : sieve_parameter_context) {pairwise_ord_bounded q : ℝ} (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : pairwise_ord_bounded * sc.T ^ b ≤ q) : pairwise_ord_bounded * sc.T ^ a ≤ q := by
  rcases le_total 0 pairwise_ord_bounded with hR | hR
  · exact le_trans (sieve_T_power_monotone sc hR hab) h
  · have := pow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.sc_T_lower_bound]) a
    nlinarith

end spectral_character_approximation.Filter
