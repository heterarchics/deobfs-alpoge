module
public import Proofs.tensor_galois_repr_matrix

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem padic_val_norm_matrix_identity (ℓ : Nat.Primes) (S : h.W.M.Sub κ) (a : 𝓞 L) (ha : a ≠ 0) :
    h.A.local_relation_at_prime ℓ (at_4 h.ω (a • (1 : Matrix κ κ (𝓞 L)))) (h.e κ S) =
      (padicValInt ℓ (Algebra.norm ℤ a) : ℝ≥0∞) * ENNReal.ofReal (finite_strict_complete_distance.theta_log_map S) :=
  h.scalar ℓ S a ha

end Ext

end additive_combinatorics_sieve.Field
