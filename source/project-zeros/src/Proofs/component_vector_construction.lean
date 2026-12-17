module

public import Proofs.sieve_weighted_bounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

namespace rational_approximation_existence_2

variable (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework)

def primary_component_vector (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) : tendsto_to_zero_transverse_tendsto.w.W.M.F :=
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  span_of_finset_pairwise Finset.univ fun ν : Fin tendsto_to_zero_transverse_tendsto.N => R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inl ν))) tendsto_to_zero_transverse_tendsto.q (X (.inl ν))

def secondary_component_vector (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) : tendsto_to_zero_transverse_tendsto.w.W.M.F :=
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  span_of_finset_pairwise Finset.univ fun bi : Fin tendsto_to_zero_transverse_tendsto.I × Fin R.chain_module_at_index => R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S (.inr bi))) tendsto_to_zero_transverse_tendsto.q (X (.inr bi))

def poincare_section_data (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') :
    product_finite_type → (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) :=
  fun o k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o

def paired_component_map (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') :
    product_finite_type → (Fin tendsto_to_zero_transverse_tendsto.I → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D (Q ^ R.r')) × (R.irreducible_complex_representation_data → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) :=
  fun o => ((fun b => basis_repr_to_zmod (tendsto_to_zero_transverse_tendsto.w.basis_poly_term 1) (Q ^ R.r') (tendsto_to_zero_transverse_tendsto.w.twisted_module_map 1 (full_theorem_hypotheses_bundle b) o)), fun k => R.auxiliary_linear_combination_independence_sieve_construction X full_theorem_hypotheses_bundle k o)

def reciprocal_x_times_one_plus_weighted_order : ℝ := (tendsto_to_zero_transverse_tendsto.x * (1 + average_gap R.dense_embedding R.supp))⁻¹

def min_reciprocal_x_pow_neg14 : ℝ := min (reciprocal_x_times_one_plus_weighted_order R) (tendsto_to_zero_transverse_tendsto.x ^ (-14 : ℝ))

end rational_approximation_existence_2


end spectral_character_approximation
