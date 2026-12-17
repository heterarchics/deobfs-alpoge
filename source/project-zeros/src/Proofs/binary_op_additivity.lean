module

public import Proofs.combined_shifted_map_entropy
import Proofs.product_metric_space_dist
import Proofs.probabilistic_independence_bounds_4
import Proofs.convex_set_binary_op

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.approximation_decomposition_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem binary_op_additivity (w : field_galois_approximation.main_construction_data_additive_combinatorics_sieve L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : product_finite_type → Γ} {T' : product_finite_type → Δ}
    (hT : uniform_random_variable (shifted_pair T T')) {x x' u u' : w.W.M.F} (hx : stabilizer_of_coloring T x) (hx' : stabilizer_of_coloring T x') (hu : stabilizer_of_coloring T' u)
    (hu' : stabilizer_of_coloring T' u') (h_alpha_coord_eq : is_nonpositive_on_special_set x) (h_nonpositive_9 : is_nonpositive_on_special_set x') (h_is_unit_4 : is_nonpositive_on_special_set u) (derivation_const : is_nonpositive_on_special_set u') :
    (x ⊞₂ u) ⊞₂ (x' ⊞₂ u') = (x ⊞₂ x') ⊞₂ (u ⊞₂ u') ∧ inner_product_form (x ⊞₂ u) (x' ⊞₂ u') = inner_product_form x x' + inner_product_form u u' := by
  haveI := w.toExt.is_dense_field_ext
  have hI := sc_butterfly_convolution.joint_valid_implies_independent hT
  have hxx' : is_nonpositive_on_special_set (x ⊞₂ x') :=
    ((additive_combinatorics_sieve.Field.field_galois_approximation.constrained_set_product_distance.nonempty_constrained_set w.tomasking_structure T).box x ⟨hx, h_alpha_coord_eq⟩ x' ⟨hx', h_nonpositive_9⟩).2
  obtain ⟨-, hip, height_product_bound_height_invariance_and_dependence⟩ := pythagorean_indep_families (W := w.W) hI h_alpha_coord_eq h_nonpositive_9 hxx' hx hx' hu hu'
  exact ⟨height_product_bound_height_invariance_and_dependence, hip⟩

end spectral_character_approximation.approximation_decomposition_bounds

end
