module
public import Proofs.field_reduction_structure

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem field_reduction_structure.equivariant_iso_map_commute {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (reduction_data : field_reduction_structure T ω P 𝔓 u f) {Γ : Type} [Group Γ]
    (a : T.group_action_on_matroid Γ) (a' : reduction_data.T'.group_action_on_matroid Γ)
    (ha : ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ reduction_data.T'.C κ, reduction_data.J κ (a'.app g S) = a.app g (reduction_data.J κ S))
    (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : reduction_data.T'.Sub κ) (hS : S ∈ reduction_data.T'.C κ) :
    a'.app g (reduction_data.iso κ' (((reduction_data.iso κ).symm S).map t)) = reduction_data.iso κ' (((reduction_data.iso κ).symm (a'.app g S)).map t) := by
  apply (reduction_data.J κ').injective
  rw [ha g _ (reduction_data.field_bridge t S hS), reduction_data.matrix_sub_property, reduction_data.matrix_sub_property, ha g S hS, subobject_map_matrix, subobject_map_matrix,
    a.map g _ _ ((reduction_data.J_int_cast_eq_J_complex S).1 hS).1]

end additive_combinatorics_sieve.Field
