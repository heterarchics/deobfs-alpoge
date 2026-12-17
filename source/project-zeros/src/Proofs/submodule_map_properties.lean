module
public import Proofs.matroid_field_bridge

@[expose] public section

noncomputable section
open scoped ENNReal
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem top_equals_T_o : B.stab_preserved_under (⊤ : M.Sub κ) = B.T.o.pow κ := by
  have h := B.approx_dual_basis (⊤ : M.Sub κ)
  exact ring_like_structure_on_relation.is_admissible_sub.antitone_eq_of_le h.1 ring_like_structure_on_relation.full_space_is_valid.1 h.1.2.1
    (le_of_eq (by rw [ring_like_structure_on_relation.full_space_is_valid.2, h.2, finite_strict_complete_distance.rank_top_formula, B.sub_unit_trivial, mul_one]))

theorem bot_eq_bot : B.stab_preserved_under (⊥ : M.Sub κ) = ⊥ := by
  have h := B.approx_dual_basis (⊥ : M.Sub κ)
  exact (ring_like_structure_on_relation.is_admissible_sub.antitone_eq_of_le ring_like_structure_on_relation.bottom_is_valid.1 h.1 bot_le
    (le_of_eq (by rw [h.2, finite_strict_complete_distance.rank_bot_zero, ring_like_structure_on_relation.bottom_is_valid.2]))).symm

theorem submodule_map_inf (S S' : M.Sub κ) : B.stab_preserved_under (S ⊓ S') = B.stab_preserved_under S ⊓ B.stab_preserved_under S' := by
  classical
  have h := B.image_intersection (1 : Matrix κ κ O) S S'
  simpa [toF, Matrix.map_one, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] using h

end additive_combinatorics_sieve.Field.field_bridge_data
