import Proofs.bilinear_form_height_correction

open scoped ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
open entropy_decomposition_determinant NumberField bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace matrix_map_sub_height_kernel

theorem matrix_map_sub (R : Type) [CommRing R] {ι κ : Type} (t t' : Matrix κ ι ℤ) :
    matrix_map_int_to_ring R (t - t') = matrix_map_int_to_ring R t - matrix_map_int_to_ring R t' :=
  Matrix.map_sub _ Int.cast_sub _ _

theorem sub_bound_from_mapped_diff (conjugate_tau : lattice_map_transform_properties) (A : masking_structure) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    {t t' : Matrix κ ι ℤ} {S : A.M.Sub ι}
    (h : S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (matrix_map_int_to_ring A.F t - matrix_map_int_to_ring A.F t') (⊥ : A.M.Sub κ)) :
    A.B.conjugate_tau ℓ S ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.preimage_2 (t - t') ⊥ := by
  rw [← matrix_map_sub] at h
  have existence_of_differentiable_determinant_function := (conjugate_tau A ℓ (t - t') S).2.2.1
  rw [inf_eq_left.2 h] at existence_of_differentiable_determinant_function
  rw [existence_of_differentiable_determinant_function]
  exact inf_le_right

end matrix_map_sub_height_kernel

theorem bilinear_form_congruence_invariance_result (conjugate_tau : lattice_map_transform_properties) : matrix_map_sub_height_kernel := by
  intro A ℓ ι κ _ _ t t' S h
  rw [structure_tate_data.local_relation_at_prime, structure_tate_data.local_relation_at_prime, integer_matrix_height_bounds.map_congr_on_fg h,
    integer_matrix_height_bounds.map_congr_on_fg (matrix_map_sub_height_kernel.sub_bound_from_mapped_diff conjugate_tau A ℓ h)]

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility.degree_bound_main_assembly.valuation_dimension_and_covering_bounds
