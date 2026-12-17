module
public import Proofs.weighted_sum_construction_3
public import Proofs.complexity_bound_proof
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.density_sieve_estimate_2
public import Proofs.sieve_approximation_bound_4
public import Proofs.good_exponent_existence
public import Proofs.equiv_unit_reindexing
public import Proofs.binomial_sum_sieve_bound
public import Proofs.sieve_measure_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.normalization_structure.symmetric_covering_existence
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.normalization_structure

private theorem sieve_decay_bound {sc : sieve_parameter_context} {Θ : ℝ} {c : ℕ} (A : ℕ) (hΘ : 1 ≤ Θ) (hc : 729 * (2 * A + 6) ≤ c)
    (h_third_3 : Θ ^ c ≤ sc.T) : zmod_equidistribution_main.sieve_decay_power sc 6 ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) := by
  have valuation_subring_integral : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h1 : Θ ^ (729 * (2 * A + 6)) ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans h_third_3
  have h2 : Θ ^ ((2 * A + 6 : ℕ) : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
    have e : Θ ^ ((2 * A + 6 : ℕ) : ℝ) = (Θ ^ (729 * (2 * A + 6))) ^ ((1 / 3 : ℝ) ^ 6) := by
      rw [← Real.rpow_natCast Θ (729 * (2 * A + 6)), ← Real.rpow_mul h_cast_nonneg_4.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  unfold zmod_equidistribution_main.sieve_decay_power
  rw [Real.rpow_neg valuation_subring_integral.le, Real.rpow_neg h_cast_nonneg_4.le]
  exact inv_anti₀ (by positivity) h2

private theorem sqrt_small_value_bounds {Θ G δ : ℝ} (A : ℕ) (hΘ : 100 ≤ Θ) (hG : G ≤ 72 * Θ ^ 4) (h_delta_nonneg_3 : 0 ≤ δ)
    (hδ : δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ))) : √(4 * δ * √G) ≤ Θ ^ (-(A : ℝ)) := by
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have hsG : √G ≤ 9 * Θ ^ 2 := by
    calc √G ≤ √((9 * Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_nonneg h_cast_nonneg_4.le 4])
      _ = 9 * Θ ^ 2 := Real.sqrt_sq (by positivity)
  have hu : Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) = (Θ ^ (-(A : ℝ))) ^ 2 * (Θ ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast (Θ ^ (-(A : ℝ))) 2, ← Real.rpow_mul h_cast_nonneg_4.le, ← Real.rpow_natCast Θ 6,
      ← Real.rpow_neg h_cast_nonneg_4.le, ← Real.rpow_add h_cast_nonneg_4]
    congr 1
    push_cast
    ring
  set u := Θ ^ (-(A : ℝ)) with hu_def
  have hu0 : 0 < u := Real.rpow_pos_of_pos h_cast_nonneg_4 _
  have h_delta_prime_bound : δ ≤ u ^ 2 * (Θ ^ 6)⁻¹ := by rw [← hu]; exact hδ
  have key : 4 * δ * √G ≤ u ^ 2 := by
    have h1 : 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) :=
      mul_le_mul (by linarith) hsG (Real.sqrt_nonneg _) (by positivity)
    have mf_height_exponent_bound : 10000 ≤ Θ ^ 2 := by nlinarith
    have theta_pow_four_pos : 36 ≤ Θ ^ 4 := by nlinarith
    have h2 : 36 * Θ ^ 2 ≤ Θ ^ 6 := by
      calc 36 * Θ ^ 2 ≤ Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_right theta_pow_four_pos (by positivity)
        _ = Θ ^ 6 := by ring
    have h3 : 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := by
      field_simp
      ring
    have h4 : (36 * Θ ^ 2) / Θ ^ 6 ≤ 1 := (div_le_one (by positivity)).2 h2
    calc 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) := h1
      _ = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := h3
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = u ^ 2 := mul_one _
  calc √(4 * δ * √G) ≤ √(u ^ 2) := Real.sqrt_le_sqrt key
    _ = u := Real.sqrt_sq hu0.le

theorem main_theorem_with_symmetric_setup (hTS : pairing_pattern_structure.main_complexity_bound_statement) (h_diff_implies_strict : additive_combinatorics_sieve.uniform_nonempty_property) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ,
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
          (fun E => build_W_prime_M_F_from_E sc.n ϖ (r - k) k g f P (restrict_fin_range k (r - k) E)) := by
  obtain ⟨c₁, h₁⟩ := main_density_estimate_sieve_approximation hTS h_diff_implies_strict
  obtain ⟨c₂, h₂⟩ := main_existence_bound_sieve_approximation
  refine ⟨max c₁ c₂, fun ce hce A => ?_⟩
  obtain ⟨C, c₃, h₃⟩ := h₁ ce ((le_max_left _ _).trans hce) (2 * A + 6)
  refine ⟨C, max (max c₃ c₂) (max 2 (729 * (2 * A + 6))), ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn r_le_theta lam_ge_hundred h_third_3 h_sep hβ hη ϖ i₀ hC hK hϖ f hf ht
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx).trans hW.2.2.1
  have beta_in_t : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx
  have wronskian_valuation_bounds_2 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ beta_in_t).trans hG
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have hc₃ : c₃ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_right _ _) (le_max_left _ _)
  have norm_inv_two_complex_le_one : 2 ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_right _ _)
  have hermitian_matrix_eq : 729 * (2 * A + 6) ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have mG : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → (g.β * sc.T) ^ c' ≤ sc.G :=
    fun c' h => (pow_le_pow_right₀ beta_in_t h).trans hG
  have h_lambda_in_adjoin : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → sc.G ^ c' ≤ sc.ω.Λ :=
    fun c' h => (pow_le_pow_right₀ wronskian_valuation_bounds_2 h).trans hΛ
  have mΘ : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_defect_lower_bound h).trans h_third_3
  have right_mul_end : ∀ c', c' ≤ max c₁ c₂ → main_hypothesis_bundle_main_sieve_estimate c' sc g := fun c' h =>
    ⟨⟨le_trans hR.1.1 (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx h)), hR.1.2⟩, integral_section_main.property_downward_in_c hR.2 analytic_approx h⟩
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := le_trans (le_self_pow₀ h_defect_lower_bound (by omega)) h_third_3
  obtain ⟨n_le_theta, h_varpi_ne_zero, hP⟩ := sieve_measure_construction.main_sieve_construction_sieve_measure_construction w.rational_linear_map_integrality norm_inv_two_complex_le_one hW r_le_theta h_scaled_bound_le_threshold h_sep hK hϖ hf ht
  generalize hm : r - k = m
  have main_conjunction_third_group_holds : m + k = r := by omega
  obtain ⟨δ, kl, h_delta_nonneg_3, h_aeval_ne_zero_8, h_intro_56⟩ : ∃ δ : ℝ, ∃ kl : ℕ, 0 ≤ δ ∧ δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) ∧
      sc.ω.weight_exception_sum_bound δ fun P => approx_pair_shift_probabilistic_independence_bounds_2 δ (build_W_prime_M_F_from_E sc.n ϖ m k g f P)
        (build_cone_element_from (w := w) r m k sc.n g i₀ kl ⌈Real.log 2 / g.η⌉₊ P) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      obtain rfl : k = r := by omega
      exact ⟨zmod_equidistribution_main.sieve_decay_power sc 6, 0, Real.rpow_nonneg valuation_subring_integral.le _, sieve_decay_bound A h_defect_lower_bound hermitian_matrix_eq h_third_3,
        h₂ w sc g (right_mul_end c₂ (le_max_right _ _)) (mG c₂ hc₂) hT (h_lambda_in_adjoin c₂ hc₂) Θ _ h1 hrn r_le_theta lam_ge_hundred (mΘ c₂ hc₂) h_sep hβ hη
          ϖ i₀ hK hϖ f hf ht i₀ 0 ⌈Real.log 2 / g.η⌉₊⟩
    · exact ⟨Θ ^ (-((2 * A + 6 : ℕ) : ℝ)), ⌈C * Real.log Θ / g.η⌉₊, Real.rpow_nonneg (by linarith) _, le_rfl,
        h₃ w sc g (right_mul_end c₁ (le_max_left _ _)) (integral_section_main.property_downward_in_c hW analytic_approx hc₃) (mG c₃ hc₃) hT (h_lambda_in_adjoin c₃ hc₃) he Θ r m k hpos
          main_conjunction_third_group_holds hrn r_le_theta lam_ge_hundred (mΘ c₃ hc₃) h_sep hβ hη ϖ i₀ hC hK hϖ f hf ht⟩
  have h_cone_bound_3 : ∀ P ∈ sc.ω.S, cone_pairing_sum (P : ℕ) sc.n (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) (truncation_cone_approximation.shifted_threshold_coefficient r m k (weighted_sum_over_partition g f)) ≤
      72 * Θ ^ 4 := by
    intro P h_weighted_homog_sum
    obtain ⟨-, hB, -⟩ := hP P h_weighted_homog_sum
    refine (sieve_measure_construction.binomial_sum_bound_sieve_measure_construction hB main_conjunction_third_group_holds).trans ?_
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have e1 : ((r : ℝ) + 1) * sc.n ≤ (2 * Θ) * Θ := mul_le_mul (by linarith) n_le_theta quadratic_form_real_part_nonnegativity (by linarith)
    have e2 : (6 * (r : ℝ)) ^ 2 ≤ (6 * Θ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((r : ℝ) + 1) * sc.n * (6 * r) ^ 2 ≤ (2 * Θ) * Θ * (6 * Θ) ^ 2 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 72 * Θ ^ 4 := by ring
  unfold prime_weight_structure.weight_exception_sum_bound at h_intro_56 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P)
    (h_intro_56.trans (h_aeval_ne_zero_8.trans (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by push_cast; linarith))))
  intro P p_eq_maximal_ideal
  simp only [Finset.mem_filter] at p_eq_maximal_ideal ⊢
  refine ⟨p_eq_maximal_ideal.1, fun hQ => p_eq_maximal_ideal.2 ?_⟩
  obtain ⟨h_aeval_in_p_2, hB, h_pow_bound_20⟩ := hP P p_eq_maximal_ideal.1
  have hA := sieve_measure_construction.equivalence_composition_with_polynomial_maps (w := w) main_conjunction_third_group_holds hrn (sc.ω.prime_lower_bound_2 P p_eq_maximal_ideal.1) h_aeval_in_p_2 sc.n_at_least_one h_varpi_ne_zero hB h_pow_bound_20 h_delta_nonneg_3 hQ
  exact fun E E' hu => (hA E E' hu).trans (sqrt_small_value_bounds A lam_ge_hundred (h_cone_bound_3 P p_eq_maximal_ideal.1) h_delta_nonneg_3 h_aeval_ne_zero_8)

end spectral_character_approximation.normalization_structure.symmetric_covering_existence
