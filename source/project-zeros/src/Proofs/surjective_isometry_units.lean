module

public import Proofs.mollifier_step_functions

@[expose] public section

noncomputable section
open scoped NNReal
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

def field_surj_onto (A : matroid_structure_entropy_decomposition_determinant_3) (u : A.M.F) : Prop := ∃ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product ∧ A.F x = u

def isometry_on_units (A : matroid_structure_entropy_decomposition_determinant_3) : Prop :=
  ∀ (ℓ : Nat.Primes) (x x' : path_x pair_index_type_entropy_decomposition_determinant), x.is_admissible_path_admissible_path_inner_product → x'.is_admissible_path_admissible_path_inner_product →
    dist ((A.pl ℓ).base_point (A.F x)) ((A.pl ℓ).base_point (A.F x')) = dist (A.F x).is_rat_of (A.F x').is_rat_of

end additive_combinatorics_sieve
