module
public import Proofs.galois_field_data_construction

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def field_surj_onto (h : masking_structure L) (u : h.W.M.F) : Prop := ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.exact_normal_structure ∧ h.W.F x = u

def isometry_on_units (h : masking_structure L) : Prop :=
  ∀ (p : transcendental_witness L) (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.exact_normal_structure → x'.exact_normal_structure →
    dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (h.W.F x)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (h.W.F x')) = dist (h.W.F x).is_rat_of (h.W.F x').is_rat_of

theorem field_isometry_holds (h : masking_structure L) : isometry_on_units h := fun p _ _ hx hx' =>
  h.distance_preservation_under_projection p hx hx'

end additive_combinatorics_sieve.Field.field_galois_approximation
