module
public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.tensor_solution_construction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.sieve_weight_lower_bound_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate spectral_character_approximation.main_sieve_estimate.main_approximation_existence spectral_character_approximation.lattice_approximation_constructions

theorem sieve_weight_lower_bound : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      (((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ : ℝ≥0) : ℝ) * Real.sqrt (log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
  refine ⟨2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc hN hR P hP
  have h_scaled_bound_le_threshold : Θ ^ 2 ≤ sc.T := hR.env.theta_power_bound_5
  have height_product_bound : sc.T ^ 2 ≤ h := hR.env.t_upper_bound
  have h_sep : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hR.env.h_log_bound_137
  have r_le_theta : (ceiling_step_count β r : ℝ) ≤ Θ := hR.ceiling_step_bound
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ ceiling_step_count β r := by
    have hpos : 0 < 60 * (r : ℝ) / β := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
      have := hN.beta_pos_x
      positivity
    have : 1 ≤ ceiling_step_count β r := Nat.one_le_iff_ne_zero.mpr (by
      unfold ceiling_step_count; exact (Nat.ceil_pos.mpr hpos).ne')
    exact_mod_cast this
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := hr1.trans r_le_theta
  have hq_inv : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
  have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
  have nonvanishing_log_representation : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have := Real.log_le_log hq_inv h_diag
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hr0 : (0 : ℝ) ≤ ceiling_step_count β r := by positivity
  have h_sum_bound_3 : log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n ≤ 2 * Θ ^ 4 := by
    unfold log_bound_expression_lattice_approximation_constructions
    have hA : (0 : ℝ) ≤ ((ceiling_step_count β r : ℝ) + 1) * (ceiling_step_count β r : ℝ) ^ 2 := by positivity
    have hB : ((ceiling_step_count β r : ℝ) + 1) * (ceiling_step_count β r : ℝ) ^ 2 ≤ (Θ + 1) * Θ ^ 2 := by
      have h1 : (ceiling_step_count β r : ℝ) + 1 ≤ Θ + 1 := by linarith
      have h2 : (ceiling_step_count β r : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 r_le_theta 2
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    calc ((ceiling_step_count β r : ℝ) + 1) * (ceiling_step_count β r : ℝ) ^ 2 * (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)
        = ((ceiling_step_count β r : ℝ) + 1) * (ceiling_step_count β r : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
      _ ≤ ((ceiling_step_count β r : ℝ) + 1) * (ceiling_step_count β r : ℝ) ^ 2 * Θ := mul_le_mul_of_nonneg_left nonvanishing_log_representation hA
      _ ≤ (Θ + 1) * Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hB (by linarith)
      _ ≤ 2 * Θ ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 3]
  have half_pow_sq : Real.sqrt (log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 4]⟩
  have hρ : (1 : ℝ) ≤ total_step_count β r := by
    unfold total_step_count; push_cast
    have : (0 : ℝ) ≤ r := by positivity
    linarith
  have hh : 0 < h := hN.h_pos
  have hpos : 0 < scaled_height h * total_step_count β r := by unfold scaled_height; positivity
  have hcoe : (((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (scaled_height h * total_step_count β r))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, scaled_product_as_nonneg_real, Real.coe_toNNReal _ hpos.le]
    push_cast; ring
  have hden : 4 * h ≤ 3 * (scaled_height h * total_step_count β r) := by
    unfold scaled_height; nlinarith
  rw [hcoe]
  have valuation_subring_integral : 0 < sc.T := by linarith
  calc (3 * (scaled_height h * total_step_count β r))⁻¹ * Real.sqrt (log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n)
      ≤ (4 * h)⁻¹ * (2 * Θ ^ 2) := by
        apply mul_le_mul (inv_anti₀ (by positivity) hden) half_pow_sq (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) := by
        apply mul_le_mul (inv_anti₀ (by positivity) (by linarith)) (by linarith) (by positivity)
          (by positivity)
    _ ≤ sc.T⁻¹ := by
        rw [show (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) = (2 * sc.T)⁻¹ by field_simp; ring]
        exact inv_anti₀ valuation_subring_integral (by linarith)
    _ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by
        unfold zmod_equidistribution_main.sieve_decay_power
        apply Real.rpow_le_rpow_of_exponent_le analytic_approx
        norm_num

end spectral_character_approximation.main_sieve_estimate.sieve_weight_lower_bound_2
