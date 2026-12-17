module
public import Proofs.matroid_field_bridge

@[expose] public section

noncomputable section
open scoped ENNReal
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem matrix_mul_image_composition (s : Matrix μ κ O) (t : Matrix κ ι O) (S : B.T.Sub ι) : B.entropy_dual_of s (B.entropy_dual_of t S) = B.entropy_dual_of (s * t) S := by
  simp only [entropy_dual_of, OrderIso.symm_apply_apply, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]

theorem identity_matrix_image_is_self [DecidableEq ι] (S : B.T.Sub ι) : B.entropy_dual_of (1 : Matrix ι ι O) S = S := by
  simp only [entropy_dual_of, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, OrderIso.apply_symm_apply]

theorem matrix_image_preimage_galois (t : Matrix κ ι O) : GaloisConnection (B.entropy_dual_of t) (B.bridge_backward_map t) := by
  intro S S'
  simp only [entropy_dual_of, bridge_backward_map]
  rw [← OrderIso.le_symm_apply]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem matrix_sum_image_subadditive (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.entropy_dual_of (t + t') S ≤ B.entropy_dual_of t S ⊔ B.entropy_dual_of t' S := by
  simp only [entropy_dual_of]
  rw [← map_sup (B.iso κ)]
  refine (B.iso κ).monotone ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matrix_to_linear_map_add]
  exact Submodule.map_add_le _ _ _

end additive_combinatorics_sieve.Field.field_bridge_data
