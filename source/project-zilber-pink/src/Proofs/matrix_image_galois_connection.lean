module
public import Proofs.matroid_field_bridge

@[expose] public section

noncomputable section
open scoped ENNReal
namespace additive_combinatorics_sieve.Field.field_bridge_data
open entropy_decomposition_determinant
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem op_inverse_composition (s : Matrix μ κ O) (t : Matrix κ ι O) (S : B.T.Sub ι) : B.graph_is_open s (B.graph_is_open t S) = B.graph_is_open (s * t) S := by
  simp only [graph_is_open, OrderIso.symm_apply_apply, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]

theorem identity_matrix_image_is_self [DecidableEq ι] (S : B.T.Sub ι) : B.graph_is_open (1 : Matrix ι ι O) S = S := by
  simp only [graph_is_open, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, OrderIso.apply_symm_apply]

theorem matrix_image_preimage_galois (t : Matrix κ ι O) : GaloisConnection (B.graph_is_open t) (B.distance_bound_for_approximants_probabilistic_independence_bounds t) := by
  intro S S'
  simp only [graph_is_open, distance_bound_for_approximants_probabilistic_independence_bounds]
  rw [← OrderIso.le_symm_apply]
  exact (matroid_structure_entropy_decomposition_determinant_4.Sub.map_comap_galois_connection t _ _).trans (OrderIso.symm_apply_le (B.iso ι))

theorem matrix_sum_image_subadditive (t t' : Matrix κ ι O) (S : B.T.Sub ι) : B.graph_is_open (t + t') S ≤ B.graph_is_open t S ⊔ B.graph_is_open t' S := by
  simp only [graph_is_open]
  rw [← map_sup (B.iso κ)]
  refine (B.iso κ).monotone ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matrix_to_linear_map_add]
  exact Submodule.map_add_le _ _ _

end additive_combinatorics_sieve.Field.field_bridge_data
