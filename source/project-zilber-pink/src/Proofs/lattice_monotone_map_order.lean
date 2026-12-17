module
public import Proofs.galois_lattice_correspondence
public import Proofs.submodule_relation_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.lattice_monotone_map
open entropy_decomposition_determinant

theorem lattice_monotone_map_preserves_order {A : matroid_structure_entropy_decomposition_determinant_3} {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : Nat.Primes)
    {t : Matrix ι ι ℤ} (ht : (matrix_map_int_to_ring ℚ t).det ≠ 0) {X Y : A.M.Sub ι} (hXY : X ≤ Y)
    (hX : matroid_structure_entropy_decomposition_determinant_3.g_S_bound t X = X) (hY : matroid_structure_entropy_decomposition_determinant_3.g_S_bound t Y = Y) : A.local_relation_at_prime ℓ t X ≤ A.local_relation_at_prime ℓ t Y := by
  have hu : IsUnit (matrix_map_int_to_ring ℚ t).det := isUnit_iff_ne_zero.mpr ht
  have h1 : matrix_map_int_to_ring ℚ t * (matrix_map_int_to_ring ℚ t)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have h2 : (matrix_map_int_to_ring ℚ t)⁻¹ * matrix_map_int_to_ring ℚ t = 1 := Matrix.nonsing_inv_mul _ hu
  have hX' : X.map (matrix_map_int_to_ring ℚ t) = X := hX
  have hY' : Y.map (matrix_map_int_to_ring ℚ t) = Y := hY
  have hc : X.preimage_2 (matrix_map_int_to_ring ℚ t) = X := by
    have e : X.map (matrix_map_int_to_ring ℚ t) = X.preimage_2 (matrix_map_int_to_ring ℚ t)⁻¹ := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 h1 h2 X
    calc X.preimage_2 (matrix_map_int_to_ring ℚ t) = (X.preimage_2 (matrix_map_int_to_ring ℚ t)⁻¹).preimage_2 (matrix_map_int_to_ring ℚ t) := by rw [← e, hX']
      _ = X.preimage_2 ((matrix_map_int_to_ring ℚ t)⁻¹ * matrix_map_int_to_ring ℚ t) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose _ _ _
      _ = X := by rw [h2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  have hb : A.conjugate_tau ℓ X = A.conjugate_tau ℓ Y ⊓ (A.conjugate_tau ℓ X).preimage_2 t := by
    have h := A.image_intersection ℓ t Y X
    rwa [hc, inf_eq_right.mpr hXY] at h
  have hm : (A.conjugate_tau ℓ X).map t = (A.conjugate_tau ℓ Y).map t ⊓ A.conjugate_tau ℓ X := by
    conv_lhs => rw [hb]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq _ _ _
  unfold matroid_structure_entropy_decomposition_determinant_3.local_relation_at_prime
  rw [hX', hY', hm]
  calc (A.pl ℓ).T.rel (A.conjugate_tau ℓ X) ((A.conjugate_tau ℓ Y).map t ⊓ A.conjugate_tau ℓ X)
      = (A.pl ℓ).T.rel (A.conjugate_tau ℓ X) ((A.conjugate_tau ℓ Y).map t) :=
        ultrafilter_limit_completeness.rel_meet_congr _ (by rw [inf_comm _ (A.conjugate_tau ℓ X), ← inf_assoc, inf_idem])
    _ ≤ (A.pl ℓ).T.rel (A.conjugate_tau ℓ Y) ((A.conjugate_tau ℓ Y).map t) :=
        ultrafilter_limit_completeness.rel_mono_left_modular_lattice_metric_3 _ ((A.conjugate_tau ℓ).mono hXY) _

end additive_combinatorics_sieve.Field.lattice_monotone_map
