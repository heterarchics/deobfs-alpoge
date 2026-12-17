import Proofs.bilinear_form_height_correction

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace matrix_map_multiplicativity
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] [Fintype μ] in
theorem map_matrix_mul_is_mul (R : Type) [CommRing R] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrix_map_int_to_ring R (s * t) = matrix_map_int_to_ring R s * matrix_map_int_to_ring R t :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem submodule_map_inf_compatibility (A : masking_structure) (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)).map (matrix_map_int_to_ring A.F t) =
      S.map (matrix_map_int_to_ring A.F t) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F s) ⊥ := by
  rw [map_matrix_mul_is_mul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq]

end matrix_map_multiplicativity

open matrix_map_multiplicativity in
theorem bilinear_form_additivity_composition_instance (conjugate_tau : lattice_map_transform_properties) : matrix_map_multiplicativity := by
  intro A ℓ ι κ μ _ _ _ s t S
  have hXY := (conjugate_tau A ℓ t S).2.2.2
  have hK : A.B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring A.F t)) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 s ⊥ ⊓ (A.B.conjugate_tau ℓ S).map t =
      (A.B.conjugate_tau ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (s * t) ⊥).map t := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, inf_right_comm, inf_eq_right.2 hXY]
  have h₁ : A.B.local_relation_at_prime ℓ (s * t) S = A.B.local_relation_at_prime ℓ s (S.map (matrix_map_int_to_ring A.F t)) +
      (A.B.pl ℓ).T.rel ((A.B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring A.F t))).map s) (((A.B.conjugate_tau ℓ S).map t).map s) := by
    rw [structure_tate_data.local_relation_at_prime, map_matrix_mul_is_mul, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    exact (A.B.pl ℓ).T.rel_add (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono s hXY) (conjugate_tau A ℓ s (S.map (matrix_map_int_to_ring A.F t))).2.2.2
  have h₂ := (A.B.pl ℓ).T.rel_decomposition_map s hXY
  rw [← (A.B.pl ℓ).T.rel_inf_eq_rel (_ ⊓ _), hK] at h₂
  have h₃ : A.B.local_relation_at_prime ℓ t (S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F (s * t)) (⊥ : A.M.Sub μ)) =
      (A.B.pl ℓ).T.rel (A.B.conjugate_tau ℓ (S.map (matrix_map_int_to_ring A.F t)) ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 s ⊥)
        ((A.B.conjugate_tau ℓ S ⊓ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (s * t) ⊥).map t) := by
    rw [structure_tate_data.local_relation_at_prime, submodule_map_inf_compatibility, (conjugate_tau A ℓ s (S.map (matrix_map_int_to_ring A.F t))).2.2.1, (conjugate_tau A ℓ (s * t) S).2.2.1]
  rw [h₁, h₃, add_assoc, ← h₂]
  rfl

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
