module

public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

def field_surj_onto (A : matroid_structure_entropy_decomposition_determinant_3) (u : A.M.F) : Prop := ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.exact_normal_structure ∧ A.F x = u

def isometry_on_units (A : matroid_structure_entropy_decomposition_determinant_3) : Prop :=
  ∀ (ℓ : Nat.Primes) (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.exact_normal_structure → x'.exact_normal_structure →
    dist ((A.pl ℓ).nonunit_iff_valuation_lt_one (A.F x)) ((A.pl ℓ).nonunit_iff_valuation_lt_one (A.F x')) = dist (A.F x).is_rat_of (A.F x').is_rat_of

end additive_combinatorics_sieve
