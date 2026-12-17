import Proofs.bilinear_form_box_bounds_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms

namespace shear_matrix_determinant

theorem det_of_is_one (N : ℤ) : (shear_update_and_product_bounds.negated_fin_embedding N).det = 1 := by
  simp [shear_update_and_product_bounds.negated_fin_embedding, Matrix.det_fin_two_of]

theorem norm_bound_of_shear_matrix_determinant {N : ℤ} {H : ℕ} (hN : |N| ≤ H) (hH : 1 ≤ H) : matrix_max_abs_entry (shear_update_and_product_bounds.negated_fin_embedding N) ≤ H := by
  unfold matrix_max_abs_entry
  refine Finset.sup_le fun p _ => ?_
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [shear_update_and_product_bounds.negated_fin_embedding]
  all_goals first | exact hH | (rw [Int.abs_eq_natAbs] at hN; exact_mod_cast hN)

theorem pairwise_nonvanishing_cross_product {F : Type} [Field F] [CharZero F] {k : ℕ} {N : Fin k → ℤ} (hN : Function.Injective N) :
    Pairwise fun v w => matrix_map_int_to_ring F (shear_update_and_product_bounds.negated_fin_embedding (N v)) 0 0 * matrix_map_int_to_ring F (shear_update_and_product_bounds.negated_fin_embedding (N w)) 0 1 ≠
      matrix_map_int_to_ring F (shear_update_and_product_bounds.negated_fin_embedding (N v)) 0 1 * matrix_map_int_to_ring F (shear_update_and_product_bounds.negated_fin_embedding (N w)) 0 0 := by
  intro v w hvw h
  simp [shear_update_and_product_bounds.negated_fin_embedding, matrix_map_int_to_ring] at h
  exact hvw (hN h).symm

end shear_matrix_determinant

open shear_matrix_determinant in
theorem solution_existence_for_injective_vectors : shear_matrix_determinant := by
  intro A k R H N z hN hle hH hz
  exact ⟨{ E := { g := fun v => matrix_map_int_to_ring A.F (shear_update_and_product_bounds.negated_fin_embedding (N v))
                  det := fun v => by rw [← Int.cast_det, det_of_is_one, Int.cast_one]; exact one_ne_zero
                  reduced_matrix_construction := pairwise_nonvanishing_cross_product hN
                  z := z
                  R := fun _ => R
                  int := fun v => (hz v).2
                  parameterized_level_map := fun v => shear_update_and_product_bounds.negated_fin_embedding (N v)
                  cast := fun _ => rfl
                  one := fun v => det_of_is_one (N v)
                  fin := fun v => (hz v).1
                  H := H
                  bound := fun v => norm_bound_of_shear_matrix_determinant (hle v) hH }
           parameterized_level_map := fun _ => rfl
           scaled_ker_projection := fun _ => rfl
           range := fun _ => rfl
           H_commutes_with_embed_lipschitz_homomorphism_fiber_function_3 := rfl
           inj := hN
           le := hle }⟩

end bounded_height_framework.algebraic_number_theory_minkowski.entropy_admissibility
