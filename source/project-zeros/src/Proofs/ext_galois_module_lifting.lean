module
public import Proofs.step_set_covering_property
public import Proofs.height_function_structure

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ext_implies_approximation_and_galois_module_lifting (h : Ext L) : approximation_by_small_measure h.W := h.dense

def construct_from_ext (h : Ext L) : spectral_character_approximation.ext_group_action_structure h where
  φ := apply_chosen_hom_to_element (ext_implies_approximation_and_galois_module_lifting h)
  spec := exists_group_element_for_finset (ext_implies_approximation_and_galois_module_lifting h)

end spectral_character_approximation.matroid_extension
