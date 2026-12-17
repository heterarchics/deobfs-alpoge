module

public import Proofs.mollifier_step_functions

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

def prime_reduction_compatibility (A : matroid_structure_entropy_decomposition_determinant_3) : Prop :=
  ∀ (P : Nat.Primes) {ι : Type} [Fintype ι] (S S' : A.M.Sub ι),
    (A.pl P).T.rank_in_subset ((A.pl P).T.shift_join 1 (A.stab_preserved_under P S) ⊓ (A.pl P).T.shift_join 1 (A.stab_preserved_under P S')) =
      finite_strict_complete_distance.is_pow_of_succ (M := (A.res P).M) (A.red P S ⊓ A.red P S')

end additive_combinatorics_sieve
