module

public import Proofs.conditional_expectation_tail
public import Proofs.filtration_error_terms
public import Proofs.fiber_uniform_random

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : main_structure_spectral_character_approximation L}

theorem tree_weight_function (E : main_structure_spectral_character_approximation L) (F : E.filtration_data_diophantine_approximation_main_10) (j : ℕ) (hj : j < F.S.r) :
    (conditional_expectation_term F j, conditional_expectation_term F j) ∈ pair_set_spectral_character_approximation E.ℛ E.g := by
  have h := F.X.unit_interval_measure
  have h1 := independent_family_measure.pair_independent_snd h
  have h2 := independent_family_measure.pair_independent_snd h1
  have hU : uniform_random_variable fun ω => F.X.U ω := independent_family_measure.pair_independent_snd h2
  have h_obtained_3 : uniform_random_variable fun ω => F.X.U ω ⟨j, hj⟩ := is_rat_approximation_projection_norm_quasirandom_bounds.scaled_construction_property_preservation.fiberwise_independent hU ⟨j, hj⟩
  refine ⟨F.m', F.S.frame_determinant_bounded, inferInstance, F.e j, F.e j, fun ω => F.X.U ω ⟨j, hj⟩,
    le_trans F.m_ge_one F.m_leq_D_n, F.m_le_sc_n, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j, filtration_truncation.spectral_index_splitting.filtration_error_term_satisfies_bounded_automorphism_family F j, F.good_sequence_properties, h_obtained_3, ?_⟩
  rw [conditional_expectation_term, dif_pos hj]

end spectral_character_approximation.main_structure_spectral_character_approximation.corrected_maps_and_height_bounds.extension_existence_and_fiber_construction

end
