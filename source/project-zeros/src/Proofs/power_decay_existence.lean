module
public import Proofs.diophantine_approximation_stability
public import Proofs.approximation_error_transfer_2
public import Proofs.indexed_set_disjointness
public import Proofs.indexed_set_covering_bound
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem power_decay_existence (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m r : ℕ) (f : quotient_valid_sections L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.filtration_data_field_galois_approximation m r f →
      E.closeness_condition m r (E.Z ^ k)⁻¹ (E.mk_word f) := by
  intro k
  obtain ⟨k', c₁, hA⟩ := approximation_error_transfer_diophantine_approximation_main_10 (L := L) k
  obtain ⟨c₂, hT⟩ := indexed_set_covering_construction.existence_of_covering_bound_indexed_set_covering_construction hH k'
  refine ⟨max c₁ c₂, fun E hE m r f h1 witt_map_eq hmn hr hch => ?_⟩
  exact hA E (main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_max_left _ _) hE) m r (E.mk_word f) h1 witt_map_eq hmn (indexed_set_covering_construction.construction_preserves_property_indexed_set_covering_construction E hch) hr
    (hT E (main_structure_spectral_character_approximation.valid_encoding_structure_conditional_midpoint_protocol.mono (le_max_right _ _) hE) m r f h1 witt_map_eq hmn hr hch)

end spectral_character_approximation.main_structure_spectral_character_approximation

end
