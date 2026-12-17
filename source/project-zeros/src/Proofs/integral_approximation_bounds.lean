module

public import Proofs.sieve_weighted_bounds
public import Proofs.large_param_existence_2
public import Proofs.diophantine_approx_bound_2
public import Proofs.log_interval_indicator_integral
public import Proofs.support_bound_inequalities

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.diophantine_approximation_threshold

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace measurable_integral_expansion

theorem measurable_partial_sum (η : ℝ) (ψ : ℕ → ℝ) (s : ℕ) : Measurable (stepped_function_value η ψ s) := by
  unfold stepped_function_value
  refine Measurable.ite (measurableSet_le measurable_const measurable_id) ?_ measurable_const
  exact measurable_from_nat.comp (Nat.measurable_floor.comp ((measurable_id.sub_const _).div_const _))

theorem interval_integrable_power_exp {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u)
    (hn : ∀ u, f u ≤ n) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => f u ^ k * Real.exp (-u)) MeasureTheory.volume a b := by
  have hc : IntervalIntegrable (fun u => n ^ k * Real.exp (-u)) MeasureTheory.volume a b :=
    (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).intervalIntegrable a b
  refine hc.mono_fun' ((hf.pow_const k).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u => ?_
  show ‖f u ^ k * Real.exp (-u)‖ ≤ n ^ k * Real.exp (-u)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (h0 u) k) (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 u) (hn u) k) (Real.exp_pos _).le

theorem integral_expansion_quadratic {f : ℝ → ℝ} (hf : Measurable f) {n : ℝ} (h0 : ∀ u, 0 ≤ f u) (hn : ∀ u, f u ≤ n)
    (a₀ r l : ℝ) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * f u - f u ^ 2 / 2) * Real.exp (-u) =
      r * a₀ * (∫ u in (0 : ℝ)..l, f u * Real.exp (-u)) - a₀ / 2 * ∫ u in (0 : ℝ)..l, f u ^ 2 * Real.exp (-u) := by
  have i_two_ge_one := interval_integrable_power_exp hf h0 hn 1 0 l
  have alpha_plus_three_le_two_pow_i_two := interval_integrable_power_exp hf h0 hn 2 0 l
  simp only [pow_one] at i_two_ge_one
  have e1 : (fun u => (r * f u - f u ^ 2 / 2) * Real.exp (-u)) =
      fun u => r * (f u * Real.exp (-u)) - (1 / 2) * (f u ^ 2 * Real.exp (-u)) := by
    funext u; ring
  rw [e1, intervalIntegral.integral_sub (i_two_ge_one.const_mul _) (alpha_plus_three_le_two_pow_i_two.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

end measurable_integral_expansion

theorem main_approximation_inequality_diophantine_approximation_threshold :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
    ∀ p ∈ R.special_primes_attached, ∀ ν : Fin tendsto_to_zero_transverse_tendsto.N,
      (R.r' * tendsto_to_zero_transverse_tendsto.a₀ * weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (R.S (.inl ν)) -
          tendsto_to_zero_transverse_tendsto.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) - tendsto_to_zero_transverse_tendsto.I * tendsto_to_zero_transverse_tendsto.a₀ * tendsto_to_zero_transverse_tendsto.x ^ (-8 : ℝ) / (4 * (Fintype.card R.irreducible_complex_representation_data : ℝ)) ≤
        ∑ τ, ∑ j ∈ Finset.range (R.L' p).alg_closure_zmod_p_unitary_approximation_setup, (R.L' p).eta_times_n1_minus_one * (R.L' p).exponential_threshold_diophantine_approximation_main_10 j *
          ((R.r' : ℝ) * ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j : ℝ) - ((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j : ℝ) * (((R.L' p).flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, hF⟩ := full_sieve_construction.std_consequences (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, hS⟩ := diophantine_approximation_bound.trivial_map_with_valuation (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, hN⟩ := support_cardinality_bound.sqrt_k_tau_S_upper_bound (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ c₃), fun threshold_n h_cubic_bound_9 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  have h1 : c₁ ≤ threshold_n := le_of_max_le_left h_cubic_bound_9
  have h2 : c₂ ≤ threshold_n := le_of_max_le_left (le_of_max_le_right h_cubic_bound_9)
  have h3 : c₃ ≤ threshold_n := le_of_max_le_right (le_of_max_le_right h_cubic_bound_9)
  obtain ⟨x₁, hF'⟩ := hF threshold_n h1 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, hS'⟩ := hS threshold_n h2 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, hN'⟩ := hN threshold_n h3 scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max (max x₁ x₂) (max x₃ 1), fun tendsto_to_zero_transverse_tendsto R hx p hp ν => ?_⟩
  have hx₁ : x₁ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx₂ : x₂ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx₃ : x₃ ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx1 : (1 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hfl := (hF' tendsto_to_zero_transverse_tendsto R hx₁).1 p (tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν)
  have hnr : (tendsto_to_zero_transverse_tendsto.sc.n : ℝ) ≤ R.r' := by exact_mod_cast (hS' tendsto_to_zero_transverse_tendsto R hx₂).1
  have hnum := hN' tendsto_to_zero_transverse_tendsto R hx₃ p hp
  have hl : 0 ≤ Real.log tendsto_to_zero_transverse_tendsto.x := Real.log_nonneg hx1
  set E := R.L' p
  set k : {k : R.irreducible_complex_representation_data // R.index_to_component k = tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν} := ⟨.inl ν, rfl⟩
  have hmeas : ∀ τ, Measurable (R.S (.inl ν) τ) := fun τ =>
    measurable_integral_expansion.measurable_partial_sum tendsto_to_zero_transverse_tendsto.η (fun j => (tendsto_to_zero_transverse_tendsto.ψ ν τ j : ℝ)) (tendsto_to_zero_transverse_tendsto.start ν)
  have h0 : ∀ τ u, 0 ≤ R.S (.inl ν) τ u := fun τ u => hfl.nonneg k τ u
  have hle : ∀ τ u, R.S (.inl ν) τ u ≤ tendsto_to_zero_transverse_tendsto.sc.n := fun τ u => by
    have hs := hfl.sum_le τ u
    have hk' : R.S (.inl ν) τ u ≤ ∑ k' : {k : R.irreducible_complex_representation_data // R.index_to_component k = tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν}, R.S k'.1 τ u :=
      Finset.single_le_sum (f := fun k' : {k : R.irreducible_complex_representation_data // R.index_to_component k = tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν} => R.S k'.1 τ u)
        (fun k' _ => hfl.nonneg k' τ u) (Finset.mem_univ k)
    linarith
  have hcell : ∀ τ, tendsto_to_zero_transverse_tendsto.a₀ * ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup, E.eta_times_n1_minus_one * E.exponential_threshold_diophantine_approximation_main_10 j *
          ((R.r' : ℝ) * (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j : ℝ) -
            (E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j : ℝ) * ((E.flat tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν)) τ j : ℝ) - 1) / 2) +
        R.r' * tendsto_to_zero_transverse_tendsto.sc.n * tendsto_to_zero_transverse_tendsto.a₀ * (2 * (E.N₁ * E.g.η) * Real.log tendsto_to_zero_transverse_tendsto.x + (⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊ : ℝ) * E.eta_times_n1_minus_one +
          E.alg_closure_zmod_p_unitary_approximation_setup * E.g.η) := fun τ =>
    log_interval_integral_bounds.step_filter_upper_bound hfl k τ hnr hl (hmeas τ)
  have hsplit : ∀ τ, tendsto_to_zero_transverse_tendsto.a₀ * ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * tendsto_to_zero_transverse_tendsto.a₀ * (∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u * Real.exp (-u)) -
        tendsto_to_zero_transverse_tendsto.a₀ / 2 * ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := fun τ =>
    measurable_integral_expansion.integral_expansion_quadratic (hmeas τ) (h0 τ) (hle τ) tendsto_to_zero_transverse_tendsto.a₀ R.r' (Real.log tendsto_to_zero_transverse_tendsto.x)
  clear hF hS hN hF' hS' hN'
  have hsum := Finset.sum_le_sum fun τ (_ : τ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L))) => hcell τ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hlhs : ∑ τ, tendsto_to_zero_transverse_tendsto.a₀ * ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x,
        ((R.r' : ℝ) * R.S (.inl ν) τ u - R.S (.inl ν) τ u ^ 2 / 2) * Real.exp (-u) =
      R.r' * tendsto_to_zero_transverse_tendsto.a₀ * weighted_integral_sum_spectral_character_approximation (Real.log tendsto_to_zero_transverse_tendsto.x) (R.S (.inl ν)) -
        tendsto_to_zero_transverse_tendsto.a₀ / 2 * ∑ τ, ∫ u in (0 : ℝ)..Real.log tendsto_to_zero_transverse_tendsto.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u) := by
    rw [Finset.sum_congr rfl fun τ _ => hsplit τ, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hlhs] at hsum
  linarith

end spectral_character_approximation.diophantine_approximation_threshold

end
