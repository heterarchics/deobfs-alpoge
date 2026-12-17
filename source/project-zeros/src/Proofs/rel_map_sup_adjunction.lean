module
public import Proofs.matroid_field_bridge

@[expose] public section

noncomputable section
open scoped ENNReal
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem to_map_sub (t : Matrix κ ι ℤ) (S : B.T.Sub ι) : B.entropy_dual_of (tocomputable_with_exp_bound t) S = S.map t := by
  rw [entropy_dual_of, B.iso_map, OrderIso.apply_symm_apply]

theorem rel_map_sup_adjunction (t : Matrix κ ι O) (A : B.T.Sub ι) (C : B.T.Sub κ) :
    B.T.rel (B.entropy_dual_of t A ⊔ C) C = B.T.rel A (B.bridge_backward_map t C) := by
  have h1 : B.entropy_dual_of t A ⊔ C = B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) := by
    rw [OrderIso.map_sup, OrderIso.apply_symm_apply]; rfl
  calc B.T.rel (B.entropy_dual_of t A ⊔ C) C
      = B.T.rel (B.iso κ (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C)) (B.iso κ ((B.iso κ).symm C)) := by
        rw [h1, OrderIso.apply_symm_apply]
    _ = B.distance_struct.rel (((B.iso ι).symm A).map t ⊔ (B.iso κ).symm C) ((B.iso κ).symm C) := B.rel_commutes _ _
    _ = B.distance_struct.rel ((B.iso ι).symm A) (((B.iso κ).symm C).preimage_2 t) := B.distance_struct.rel_map _ _ _
    _ = B.T.rel A (B.bridge_backward_map t C) := by
        rw [← B.rel_commutes, OrderIso.apply_symm_apply]; rfl

end additive_combinatorics_sieve.Field.field_bridge_data
