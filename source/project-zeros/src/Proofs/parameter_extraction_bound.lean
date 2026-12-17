module
public import Proofs.sieve_hypothesis_bundle

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

theorem parameter_extraction_with_bounds (c₀ : ℕ) : ∃ c : ℕ, c₀ ≤ c ∧ ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc δ δ₁ o e Λ : ℝ} {q₁ q₂ q' : ℕ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc δ δ₁ o e Λ → 0 < q₂ →
    4 ^ ceiling_step_count β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    ∃ select_dimension q₁' R' : ℕ, 0 < select_dimension ∧ 0 < q₁' ∧ (q₂ : ℝ) * sc.T ^ 10 ≤ select_dimension ∧ (select_dimension : ℝ) * sc.T ^ 4 ≤ q' ∧
      4 ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * select_dimension ≤ q₁' ∧ (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ ∧ (q₂ : ℝ) ≤ q₁' ∧
      scaled_height h * total_step_count β r * sc.G ^ 2 + 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  refine ⟨c₀ + 22, by omega, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc δ δ₁ o e Λ q₁ q₂ q' hN hR hq₂ hq₁ hq'
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := hR.env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have z_sub_x_ne_zero : (8 : ℝ) ≤ 10 ^ 5000 :=
    calc (8 : ℝ) ≤ 10 ^ 1 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have cast_expansion_eq : (8 : ℝ) ≤ sc.T := z_sub_x_ne_zero.trans hT
  clear z_sub_x_ne_zero hT
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have hβ := hN.beta_pos_x
  have hrN : (r : ℝ) ≤ ceiling_step_count β r := by
    have h1 : (r : ℝ) ≤ 60 * r / β := by
      rw [le_div_iff₀ hβ]
      have := hN.beta_bound_4
      have : (0 : ℝ) ≤ r := by positivity
      nlinarith
    exact h1.trans (Nat.le_ceil _)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.h_r_ge_one_2
  have hN1 : (1 : ℝ) ≤ ceiling_step_count β r := hr1.trans hrN
  have h_defect_lower_bound : 1 ≤ Θ := hN1.trans hR.ceiling_step_bound
  have h_meet_step : (ceiling_step_count β r : ℝ) ≤ sc.T :=
    hR.ceiling_step_bound.trans ((le_self_pow₀ h_defect_lower_bound (by omega)).trans hR.env.theta_power_bound_5)
  have h_q2_ge_one : (1 : ℝ) ≤ q₂ := by exact_mod_cast hq₂
  have h_val_subring_ne_zero : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
  have hA1 : (1 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := one_le_mul_of_one_le_of_one_le h_q2_ge_one h_val_subring_ne_zero
  have h_ceil_le_2 : (q₂ : ℝ) * sc.T ^ 10 ≤ (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := Nat.le_ceil _
  have h_ceil_bound_19 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 by positivity)
    linarith
  have four_n_le_bound : (1 : ℝ) ≤ (4 : ℝ) ^ ceiling_step_count β r := one_le_pow₀ (by norm_num)
  have hB1 : (1 : ℝ) ≤ (4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 := by
    have : (1 : ℝ) ≤ (ceiling_step_count β r : ℝ) + 1 := by linarith
    have := one_le_mul_of_one_le_of_one_le four_n_le_bound this
    exact one_le_mul_of_one_le_of_one_le this h_val_subring_ne_zero
  have h_ceil_bound_8 : ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) ≤
      (4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    have : (0 : ℝ) ≤ ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) := by positivity
    nlinarith
  have hX1 : (1 : ℝ) ≤
      (4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) := by
    linarith
  have hρ : ((total_step_count β r : ℕ) : ℝ) ≤ 3 * sc.T := by
    simp only [total_step_count]; push_cast; linarith
  have env_sum_bound : sc.T ^ (c₀ + 22) ≤ h := hR.env.t_upper_bound
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans env_sum_bound
  have h_mem_t : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  have hG : h * sc.T ≤ sc.G :=
    (le_self_pow₀ h_mem_t (by omega)).trans hR.env.threshold_bound_5
  have h_quadratic_form_lattice_bounds : (8 : ℝ) ≤ sc.G := by nlinarith
  refine ⟨⌈(q₂ : ℝ) * sc.T ^ 10⌉₊,
    ⌈(4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊,
    ⌈scaled_height h * (total_step_count β r : ℝ) * sc.G ^ 2 + 2⌉₊, ?_, ?_, h_ceil_le_2, ?_, ?_, ?_, ?_, Nat.le_ceil _, ?_⟩
  · exact Nat.ceil_pos.mpr (by positivity)
  · exact Nat.ceil_pos.mpr (by linarith)
  · have reduction_coordinate_height_dichotomy : (2 : ℝ) ≤ sc.T ^ 6 := by
      have : sc.T ≤ sc.T ^ 6 := le_self_pow₀ analytic_approx (by norm_num)
      linarith
    have one_minus_s_sq : (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 20 := by
      calc (2 : ℝ) * sc.T ^ 14 ≤ sc.T ^ 6 * sc.T ^ 14 := by gcongr
        _ = sc.T ^ 20 := by ring
    calc ((⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) : ℝ) * sc.T ^ 4 ≤ 2 * ((q₂ : ℝ) * sc.T ^ 10) * sc.T ^ 4 := by
          gcongr
      _ = (q₂ : ℝ) * (2 * sc.T ^ 14) := by ring
      _ ≤ (q₂ : ℝ) * sc.T ^ 20 := by gcongr
      _ ≤ q' := hq'
  · exact_mod_cast Nat.le_ceil _
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤
      (4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 * (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ) by positivity)
    have h2 : (4 : ℝ) * ((ceiling_step_count β r : ℝ) + 1) ≤ sc.T ^ 2 := by nlinarith
    have hPc : (0 : ℝ) ≤ sc.T ^ c₀ := by positivity
    calc ((⌈(4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ)⌉₊ : ℕ) : ℝ) * sc.T ^ c₀
        ≤ (2 * ((4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 *
            (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))) * sc.T ^ c₀ := by gcongr; linarith
      _ ≤ (2 * ((4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 *
            (2 * ((q₂ : ℝ) * sc.T ^ 10)))) * sc.T ^ c₀ := by gcongr
      _ = (4 : ℝ) ^ ceiling_step_count β r * (4 * ((ceiling_step_count β r : ℝ) + 1)) * sc.T ^ (20 + c₀) * q₂ := by ring
      _ ≤ (4 : ℝ) ^ ceiling_step_count β r * sc.T ^ 2 * sc.T ^ (20 + c₀) * q₂ := by gcongr
      _ = (4 : ℝ) ^ ceiling_step_count β r * sc.T ^ (c₀ + 22) * q₂ := by ring
      _ ≤ q₁ := hq₁
  · have : (q₂ : ℝ) ≤ (q₂ : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) h_val_subring_ne_zero
    have := Nat.le_ceil ((4 : ℝ) ^ ceiling_step_count β r * ((ceiling_step_count β r : ℝ) + 1) * sc.T ^ 10 *
      (⌈(q₂ : ℝ) * sc.T ^ 10⌉₊ : ℕ))
    linarith
  · have hc := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ scaled_height h * (total_step_count β r : ℝ) * sc.G ^ 2 + 2 by
      unfold scaled_height; positivity)
    have homogeneous_degree : scaled_height h * (total_step_count β r : ℝ) ≤ 5 * sc.G := by
      unfold scaled_height
      have h0 : (0 : ℝ) ≤ h := by linarith
      calc 7 / 5 * h * (total_step_count β r : ℝ) ≤ 7 / 5 * h * (3 * sc.T) := by gcongr
        _ = 21 / 5 * (h * sc.T) := by ring
        _ ≤ 5 * sc.G := by nlinarith
    have term_pfijol : (0 : ℝ) ≤ sc.G ^ 2 := by positivity
    have h3 : scaled_height h * (total_step_count β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G ^ 3 := by
      calc scaled_height h * (total_step_count β r : ℝ) * sc.G ^ 2 ≤ 5 * sc.G * sc.G ^ 2 := by gcongr
        _ = 5 * sc.G ^ 3 := by ring
    have field_descent_to_valuation : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 8 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 8 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := by gcongr
        _ = sc.G ^ 4 := by ring
    linarith

end spectral_character_approximation.main_sieve_estimate.main_approximation_error_bound
