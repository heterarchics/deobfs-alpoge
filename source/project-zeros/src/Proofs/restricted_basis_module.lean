module
public import Proofs.basis_module_reduction
public import Proofs.resultant_ring_map
public import Proofs.padic_relative_measure
public import Proofs.indicator_matrix_lattice

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space matrix_step_filtration_foundations

namespace reduction_data_field_valuation_galois
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : finite_strict_complete_distance.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : field_bridge_data 𝔽 O M P 𝔓} {ι : O →+* algebraic_closure_zmod P} {R : finite_strict_complete_distance.{0} (algebraic_closure_zmod P)}
  (Z : reduction_data_field_valuation_galois B ι R)

theorem restrict_basis_is_basis (𝔟 : integral_element_structure M) : (Z.basis_to_module_map 𝔟).is_stable_under_polynomials := by
  intro α β e
  have key : ∀ a b : O,
      (Z.red (𝔟.b e)).map (bidiagonal_matrix (ι a) (ι b) e) ≤ Z.red (𝔟.b (e + 1)) := by
    intro a b
    have h1 := Z.image_map_matrix_compatibility (bidiagonal_matrix a b e) (𝔟.b e)
    rw [linear_resultant_commutes_with_ring_map] at h1
    refine h1.trans (Z.red.monotone ?_)
    simp only [toF]
    rw [linear_resultant_commutes_with_ring_map]
    exact 𝔟.sat.mul _ _ e
  have hsplit : bidiagonal_matrix α β e = α • bidiagonal_matrix (1 : algebraic_closure_zmod P) 0 e + β • bidiagonal_matrix (0 : algebraic_closure_zmod P) 1 e := by
    ext i j
    simp only [bidiagonal_matrix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  show (Z.red (𝔟.b e)).map (bidiagonal_matrix α β e) ≤ Z.red (𝔟.b (e + 1))
  rw [hsplit]
  refine (padic_matrix_height_bounds.map_add_le_sup_cocycle_rotation_degree_bounds _ _ _).trans (sup_le ?_ ?_)
  · refine (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ _).trans ?_
    simpa using key 1 0
  · refine (matroid_structure_entropy_decomposition_determinant_4.Sub.map_smul_le _ _ _).trans ?_
    simpa using key 0 1

end reduction_data_field_valuation_galois

end additive_combinatorics_sieve.Field
