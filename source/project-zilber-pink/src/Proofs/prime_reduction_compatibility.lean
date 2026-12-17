module

public import Proofs.sieve_truncated_sequence

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

def prime_reduction_compatibility (A : matroid_structure_entropy_decomposition_determinant_3) : Prop :=
  ∀ (P : Nat.Primes) {ι : Type} [Fintype ι] (S S' : A.M.Sub ι),
    (A.pl P).T.rank_in_subset ((A.pl P).T.holds_for_small_eta 1 (A.conjugate_tau P S) ⊓ (A.pl P).T.holds_for_small_eta 1 (A.conjugate_tau P S')) =
      finite_strict_complete_distance.theta_log_map (M := (A.res P).M) (A.red P S ⊓ A.red P S')

end additive_combinatorics_sieve
