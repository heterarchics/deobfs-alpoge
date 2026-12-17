module

public import Proofs.sieve_weighted_bounds
public import Proofs.weighted_sum_truncation
public import Proofs.flat_sieve_support
public import Proofs.sieve_threshold_existence_3
public import Proofs.step_function_discretization
public import Proofs.diophantine_approximation_sieve_2
public import Proofs.sieve_support_bounds
public import Proofs.cardinality_bound_exist

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem full_sieve_construction.std_consequences :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ threshold_n : ℕ, c₀ ≤ threshold_n → ∀ (scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B) (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework), x₀ ≤ tendsto_to_zero_transverse_tendsto.x →
      (∀ p : R.supp, ∀ b : Fin tendsto_to_zero_transverse_tendsto.I,
        (R.L' p).flat_structure_diophantine_approximation_main_10 tendsto_to_zero_transverse_tendsto.a₀ (fun k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b} => R.S k.1) tendsto_to_zero_transverse_tendsto.sc.n ⌈tendsto_to_zero_transverse_tendsto.x ^ (a + 3)⌉₊) ∧
      (∀ (p : R.supp) (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
          R.S k ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ (tendsto_to_zero_transverse_tendsto.log_sq_ceiling : ℝ) / 2) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → ∀ (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ),
        ∑ i ∈ Finset.range ((R.L' p).alg_closure_zmod_p_unitary_approximation_setup + 1), ∑ k ∈ Finset.univ.filter (fun k => R.index_to_component k = b),
          R.S k ((R.L' p).dual_pair_condition_orthogonal_partial_sums_bilinear_forms ^ i * τ) (u + i * Real.log (R.L' p).P) ≤ tendsto_to_zero_transverse_tendsto.sc.n) ∧
      (∀ k, chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) ∧
      is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q ∧ is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling R.q' ∧
      (∀ p : R.supp, (R.L' p).size_condition_diophantine_approximation_main_10_3 tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q ∧ (R.L' p).good_norm_condition tendsto_to_zero_transverse_tendsto.log_sq_ceiling (tendsto_to_zero_transverse_tendsto.log_sq_ceiling / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((tendsto_to_zero_transverse_tendsto.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.special_primes_attached, (R.L' p).size_condition_diophantine_approximation_main_10_3 tendsto_to_zero_transverse_tendsto.sc.n R.r' tendsto_to_zero_transverse_tendsto.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).good_norm_condition tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.sc.n R.q') ∧
      (Fintype.card tendsto_to_zero_transverse_tendsto.w.D : ℝ) * R.q' ≤ R.sc'.τ * tendsto_to_zero_transverse_tendsto.q / 32 ∧
      (Fintype.card R.irreducible_complex_representation_data : ℝ) ≤ R.Z ∧ R.complexity_bound_independence_sieve_construction ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₁, h₁⟩ := sieve_support_properties.flat (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₂, h₂⟩ := sieve_support_properties.sieve_main_existence (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₃, h₃⟩ := sieve_support_properties.to_witness (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₄, h₄⟩ := sieve_support_properties.filter_at_infinity (L := L) β₀ A a K₀ Q cH
  obtain ⟨h_witness_20, h₅⟩ := sieve_support_properties.ite_equiv (L := L) β₀ A a K₀ Q cH
  obtain ⟨c₆, h₆⟩ := sieve_support_properties.fiber_count_table (L := L) β₀ A a K₀ Q cH
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max h_witness_20 c₆)))), fun threshold_n hc scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B => ?_⟩
  simp only [max_le_iff] at hc
  obtain ⟨hc₁, hc₂, hc₃, hc₄, h_model_bounded, c6_ne_zero⟩ := hc
  obtain ⟨x₁, g₁⟩ := h₁ threshold_n hc₁ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₂, g₂⟩ := h₂ threshold_n hc₂ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₃, g₃⟩ := h₃ threshold_n hc₃ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₄, g₄⟩ := h₄ threshold_n hc₄ scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₅, upper_bound_2⟩ := h₅ threshold_n h_model_bounded scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  obtain ⟨x₆, x_nnreal⟩ := h₆ threshold_n c6_ne_zero scalar_multiple_of_set_sequence cubic_degree_bound_bounded_height_framework c B
  refine ⟨max x₁ (max x₂ (max x₃ (max x₄ (max x₅ x₆)))), fun tendsto_to_zero_transverse_tendsto R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨hx₁, hx₂, hx₃, integral_point_val, x_le_closure, h_x6_le_x⟩ := hx
  have f := g₁ tendsto_to_zero_transverse_tendsto R hx₁
  obtain ⟨o₁, o₂⟩ := g₂ tendsto_to_zero_transverse_tendsto R hx₂
  have t := g₃ tendsto_to_zero_transverse_tendsto R hx₃
  obtain ⟨a₁, a₂, a₃⟩ := g₄ tendsto_to_zero_transverse_tendsto R integral_point_val
  obtain ⟨s₁, s₂, s₃⟩ := upper_bound_2 tendsto_to_zero_transverse_tendsto R x_le_closure
  obtain ⟨k₁, k₂⟩ := x_nnreal tendsto_to_zero_transverse_tendsto R h_x6_le_x
  exact ⟨f, o₁, o₂, t, a₁, a₂, s₁, s₂, s₃, a₃, k₁, k₂⟩

end spectral_character_approximation
