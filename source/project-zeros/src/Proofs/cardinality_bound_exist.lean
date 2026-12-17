module

public import Proofs.sieve_weighted_bounds
public import Proofs.weighted_sum_truncation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.sieve_support_properties

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem fiber_count_table :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      (Fintype.card R.irreducible_complex_representation_data : ℝ) ≤ R.Z ∧ R.complexity_bound_independence_sieve_construction ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun threshold_n _ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ⟨8, fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by linarith
  have hx0 : (0 : ℝ) < tendsto_to_zero_transverse_tendsto.x := by linarith
  have ha := R.a_nonneg
  have h_log_height_nonneg_4 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ a := Real.rpow_nonneg hx0.le _
  have h_x_cubed_le : tendsto_to_zero_transverse_tendsto.x ^ a ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have house_pow_le_pow_house : 8 * tendsto_to_zero_transverse_tendsto.x ^ (a + 3) ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := by
    have h1 : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) = tendsto_to_zero_transverse_tendsto.x ^ (a + 3) * tendsto_to_zero_transverse_tendsto.x ^ (3 * a + 117) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h2 : tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x ^ (3 * a + 117) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at h2
    rw [h1]
    have : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
    nlinarith
  have zero_character_bounded_denominator : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.q0_prime.one_lt.le
  have h_pow_ineq_10 : (8 : ℝ) ≤ R.q₀ := by
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    calc (8 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := hx
      _ = tendsto_to_zero_transverse_tendsto.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ tendsto_to_zero_transverse_tendsto.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 hE
      _ ≤ R.q₀ := R.analytic_closure_bound
  have log_eight_eq : (2 : ℝ) ≤ Real.log R.q₀ := by
    have z_sub_x_ne_zero : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) h_pow_ineq_10
    linarith
  have h_setoid_ker_pos : 0 < R.rescaled_eta := by
    unfold full_sieve_construction.rescaled_eta
    exact div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2) (by exact_mod_cast R.h_m0_pos)
  have h_ker_bound : R.rescaled_eta ≤ 1 / 10 := by
    unfold full_sieve_construction.rescaled_eta
    have : tendsto_to_zero_transverse_tendsto.η / R.M₀ ≤ tendsto_to_zero_transverse_tendsto.η :=
      div_le_self (le_trans (Real.rpow_pos_of_pos hx0 _).le tendsto_to_zero_transverse_tendsto.eta_lower_bound_2) (by exact_mod_cast R.h_m0_pos)
    linarith [tendsto_to_zero_transverse_tendsto.eta_bound_7]
  have hpc : (R.chain_module_at_index : ℝ) ≤ 3 * R.log_q_zero := grid_count_bound h_setoid_ker_pos h_ker_bound (by simpa [full_sieve_construction.log_q_zero] using log_eight_eq)
  have h_approx_cond_14 : R.log_q_zero = Real.log R.q₀ := rfl
  have hlq : Real.log R.q₀ ≤ R.q₀ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < R.q₀)]
  have hcard : (Fintype.card R.irreducible_complex_representation_data : ℝ) = tendsto_to_zero_transverse_tendsto.N + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hP : (Fintype.card R.irreducible_complex_representation_data : ℝ) ≤ 4 * tendsto_to_zero_transverse_tendsto.x ^ a * R.q₀ := by
    rw [hcard]
    have p_prime_complex_def : (R.chain_module_at_index : ℝ) ≤ 3 * R.q₀ := by linarith
    have h_chain_nonneg : (0 : ℝ) ≤ R.chain_module_at_index := Nat.cast_nonneg _
    have h1 : (tendsto_to_zero_transverse_tendsto.N : ℝ) + tendsto_to_zero_transverse_tendsto.I * R.chain_module_at_index ≤ tendsto_to_zero_transverse_tendsto.x ^ a + tendsto_to_zero_transverse_tendsto.x ^ a * (3 * R.q₀) :=
      add_le_add tendsto_to_zero_transverse_tendsto.lattice_norm_exp_bound (mul_le_mul tendsto_to_zero_transverse_tendsto.principal_ideal_in_integral_closure p_prime_complex_def h_chain_nonneg h_log_height_nonneg_4)
    nlinarith [mul_le_mul_of_nonneg_left zero_character_bounded_denominator h_log_height_nonneg_4]
  have one_point_weighted_sum_probabilistic_independence_bounds : tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) * R.q₀ ≤ R.Z := by
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ zero_character_bounded_denominator (by omega)
    have := R.z_upper_bound
    have hxp : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [mul_le_mul_of_nonneg_left hq hxp]
  have coeff_zero_ne_zero_x : (0 : ℝ) ≤ R.q₀ := by linarith
  have sqrt_nonneg_2 : 0 ≤ tendsto_to_zero_transverse_tendsto.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
  have hmid : 4 * tendsto_to_zero_transverse_tendsto.x ^ a * R.q₀ ≤ tendsto_to_zero_transverse_tendsto.x ^ (4 * (a + 30)) * R.q₀ := by
    nlinarith [mul_le_mul_of_nonneg_right h_x_cubed_le coeff_zero_ne_zero_x, mul_le_mul_of_nonneg_right house_pow_le_pow_house coeff_zero_ne_zero_x,
      mul_nonneg sqrt_nonneg_2 coeff_zero_ne_zero_x]
  have hd : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := by
    have hdc : (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only := tendsto_to_zero_transverse_tendsto.w.entropy_admissible.norm_le_total_norm
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := tendsto_to_zero_transverse_tendsto.transcendental_adjoin_dedekind_finite.bound_le_S
    have rank_subset_le : Real.log tendsto_to_zero_transverse_tendsto.x ≤ tendsto_to_zero_transverse_tendsto.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 tendsto_to_zero_transverse_tendsto.w.supported_by_K_only with h1 | h1
    · have : tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ≤ tendsto_to_zero_transverse_tendsto.w.supported_by_K_only ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  refine ⟨by linarith, ?_⟩
  have hx3 : tendsto_to_zero_transverse_tendsto.x ^ (a + 3) = tendsto_to_zero_transverse_tendsto.x ^ a * tendsto_to_zero_transverse_tendsto.x ^ 3 := by
    rw [Real.rpow_add hx0]; congr 1; exact_mod_cast Real.rpow_natCast tendsto_to_zero_transverse_tendsto.x 3
  have hP0 : (0 : ℝ) ≤ Fintype.card R.irreducible_complex_representation_data := Nat.cast_nonneg _
  have moller_character_formula : (0 : ℝ) ≤ Fintype.card tendsto_to_zero_transverse_tendsto.w.D := Nat.cast_nonneg _
  have h_log_pos_6 : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.q := le_trans (sq_nonneg _) tendsto_to_zero_transverse_tendsto.x_sq_log_bound
  have h4 : 0 ≤ 4 * tendsto_to_zero_transverse_tendsto.x ^ a * R.q₀ := by positivity
  have hH : R.complexity_bound_independence_sieve_construction ≤ 4 * tendsto_to_zero_transverse_tendsto.x ^ a * R.q₀ * tendsto_to_zero_transverse_tendsto.x * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) := by
    unfold full_sieve_construction.complexity_bound_independence_sieve_construction
    exact mul_le_mul (mul_le_mul hP hd moller_character_formula h4) tendsto_to_zero_transverse_tendsto.log_cubic_upper_bound_nested_product_and_log_cubic_bounds h_log_pos_6 (mul_nonneg h4 hx0.le)
  have z_sub_x_ne_zero : 4 * tendsto_to_zero_transverse_tendsto.x ^ a * R.q₀ * tendsto_to_zero_transverse_tendsto.x * (2 * tendsto_to_zero_transverse_tendsto.x ^ 2) = 8 * tendsto_to_zero_transverse_tendsto.x ^ (a + 3) * R.q₀ := by
    rw [hx3]; ring
  nlinarith [mul_le_mul_of_nonneg_right house_pow_le_pow_house coeff_zero_ne_zero_x]

end spectral_character_approximation.sieve_support_properties
