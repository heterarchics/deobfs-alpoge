module
public import Proofs.galois_data_reduction

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def field_surj_onto (h : masking_structure L) (u : h.W.M.F) : Prop := ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product ∧ h.W.F x = u

def isometry_on_units (h : masking_structure L) : Prop :=
  ∀ (p : place_type_measure_minkowski_constructions L) (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.is_admissible_path_admissible_path_inner_product → x'.is_admissible_path_admissible_path_inner_product →
    dist ((h.pair_equiv_fin_mul p).base_point (h.W.F x)) ((h.pair_equiv_fin_mul p).base_point (h.W.F x')) = dist (h.W.F x).is_rat_of (h.W.F x').is_rat_of

theorem field_isometry_holds (h : masking_structure L) : isometry_on_units h := fun p _ _ hx hx' =>
  h.pl_preserves_distance p hx hx'

end additive_combinatorics_sieve.Field.field_galois_approximation
