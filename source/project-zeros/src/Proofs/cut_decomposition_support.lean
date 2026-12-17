module

public import Proofs.component_vector_construction
public import Proofs.independent_sum_decompose
public import Proofs.independence_sieve_construction

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace rational_approximation_existence_2

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {tendsto_to_zero_transverse_tendsto : sieve_data_spectral_character_approximation L β₀ A a c B} {K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework : ℕ}

theorem cut_decomposition_and_support_bound (R : full_sieve_construction tendsto_to_zero_transverse_tendsto K₀ Q cH scalar_multiple_of_set_sequence threshold_n cubic_degree_bound_bounded_height_framework) (X : R.irreducible_complex_representation_data → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q)
    (full_theorem_hypotheses_bundle : Fin tendsto_to_zero_transverse_tendsto.I → product_finite_type → vec_mod_q tendsto_to_zero_transverse_tendsto.w.D R.q') (hX : R.independence_condition_independence_sieve_construction X full_theorem_hypotheses_bundle)
    (hT : ∀ k, chain_and_tails_property tendsto_to_zero_transverse_tendsto.w R.sc' R.nat_matrix_to_real R.B' tendsto_to_zero_transverse_tendsto.log_sq_ceiling (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k))) (hA : is_admissible_packing tendsto_to_zero_transverse_tendsto.w R.sc' tendsto_to_zero_transverse_tendsto.log_sq_ceiling tendsto_to_zero_transverse_tendsto.q) :
    R.construct_height_function X = primary_component_vector R X ⊞₂ secondary_component_vector R X ∧ is_nonpositive_on_special_set (R.construct_height_function X) ∧ 0 ≤ average_gap R.dense_embedding R.supp := by
  haveI := tendsto_to_zero_transverse_tendsto.q_ne_zero_2
  have hU : uniform_random_variable fun o k => X k o := by
    have h1 : uniform_random_variable (shifted_pair (fun o k => X k o) (fun o b => full_theorem_hypotheses_bundle b o)) := hX
    exact independent_family_measure.indep_fst h1
  have hN : ∀ k, is_nonpositive_on_special_set (R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) tendsto_to_zero_transverse_tendsto.q (X k)) := fun k =>
    R.ℛ.apply_satisfies (X k) (hT k) hA (R.X_k_satisfies_independence_sieve_construction hX k)
  have hF : ∀ k, stabilizer_of_coloring (X k) (R.ℛ.sieve_map_definition (galois_indicator_family tendsto_to_zero_transverse_tendsto.a₀ (R.S k)) tendsto_to_zero_transverse_tendsto.q (X k)) := fun k =>
    R.ℛ.fix (X k) (hT k) hA (R.X_k_satisfies_independence_sieve_construction hX k)
  refine ⟨?_, ?_, ?_⟩
  · exact sieve_data_structure_spectral_character_approximation.independent_sum_sum_type_decompose (Γ := fun _ => vec_mod_q tendsto_to_zero_transverse_tendsto.w.D tendsto_to_zero_transverse_tendsto.q) hU _ hN hF
  · exact full_sieve_construction.finite_sum_preserves_property_independence_sieve_construction tendsto_to_zero_transverse_tendsto.w _ _ fun k _ => hN k
  · refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (R.dense_embedding p).approximation_bound_nonneg
    simp only [Ext.normalized_log_norm_field_ext_galois_submodule]
    exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

end rational_approximation_existence_2

end spectral_character_approximation
