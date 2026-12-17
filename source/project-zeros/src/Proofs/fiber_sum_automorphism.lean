module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.stepped_function_inequalities

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

theorem sum_over_fiber_equals_total (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (hx : 1 ≤ tendsto_to_zero_transverse_tendsto.x) (b : Fin tendsto_to_zero_transverse_tendsto.I) (τ : L ≃ₐ[ℚ] L) (u : ℝ) :
    ∑ k : {k : R.irreducible_complex_representation_data // R.index_to_component k = b}, R.S k.1 τ u = R.augmented_basis_function b τ u := by
  classical
  have hx0 : 0 < tendsto_to_zero_transverse_tendsto.x := by linarith
  have hη : 0 < tendsto_to_zero_transverse_tendsto.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) tendsto_to_zero_transverse_tendsto.eta_lower_bound_2
  have pow_le_pow_5 : tendsto_to_zero_transverse_tendsto.x ^ (-6 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have rational_in_zmultiples_implies_zero : 0 < R.rescaled_eta := by
    unfold full_sieve_construction.rescaled_eta
    exact div_pos hη (by exact_mod_cast R.h_m0_pos)
  have hf1 : R.rescaled_eta ≤ 1 / 10 := by
    unfold full_sieve_construction.rescaled_eta
    have := R.eta_bound_2
    have h1 : tendsto_to_zero_transverse_tendsto.η * tendsto_to_zero_transverse_tendsto.x ^ (-6 : ℝ) ≤ tendsto_to_zero_transverse_tendsto.η := mul_le_of_le_one_right hη.le pow_le_pow_5
    linarith [tendsto_to_zero_transverse_tendsto.eta_bound_7]
  have hL : 0 ≤ R.log_q_zero := by
    unfold full_sieve_construction.log_q_zero
    exact Real.log_nonneg (by exact_mod_cast R.q0_prime.one_lt.le)
  rw [← Finset.sum_subtype (Finset.univ.filter fun k => R.index_to_component k = b) (fun k => by simp)
    (fun k => R.S k τ u)]
  simp only [full_sieve_construction.augmented_basis_function, Pi.add_apply]
  rw [Finset.sum_filter, Fintype.sum_sum_type]
  congr 1
  · unfold sieve_data_spectral_character_approximation.field_access fiber_sum_of_weighted_function
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : tendsto_to_zero_transverse_tendsto.block_diagonal_matrix_house_bound_infrastructure ν = b <;> simp [h, full_sieve_construction.index_to_component, full_sieve_construction.S]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single b (fun b' _ hb' => Finset.sum_eq_zero fun j _ => by simp [full_sieve_construction.index_to_component, hb'])
      (by simp)]
    simp only [full_sieve_construction.index_to_component, full_sieve_construction.S, ↓reduceIte]
    rw [Fin.sum_univ_eq_sum_range (fun i => indexed_windowed_function R.rescaled_eta R.log_q_zero tendsto_to_zero_transverse_tendsto.sc.n (tendsto_to_zero_transverse_tendsto.field_access b) i τ u) R.chain_module_at_index]
    exact shift_decomposition_sum rational_in_zmultiples_implies_zero hf1 hL τ u

end spectral_character_approximation.stepped_function_inequalities
