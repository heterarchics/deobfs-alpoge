import Proofs.height_product_formulation
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem binary_valued_function_height_and_lattice_definitions (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    unit_vector_matrix (K := K) n r j = 0 ∨ unit_vector_matrix (K := K) n r j = 1 := by
  unfold unit_vector_matrix
  split_ifs <;> simp

omit [NumberField K] in
private theorem infinite_place_product_eq_one (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : infinite_place_sup_norm_height_and_lattice_definitions w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold infinite_place_sup_norm_height_and_lattice_definitions
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem finite_place_product_eq_one_height_and_lattice_definitions (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : finite_place_sup_norm v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold finite_place_sup_norm
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem sum_of_binary_function_is_zero (n : ℕ) (r : Fin (n + 1)) : height_with_unity_prepended (unit_vector_matrix (K := K) n r) = 0 := by
  unfold height_with_unity_prepended degree_weight_finsupp height_product_height_and_lattice_definitions
  simp [infinite_place_product_eq_one _ _ (binary_valued_function_height_and_lattice_definitions (K := K) n r),
    finite_place_product_eq_one_height_and_lattice_definitions _ _ (binary_valued_function_height_and_lattice_definitions (K := K) n r)]

theorem discriminant_log_identity_main_result : discriminant_log_identity_statement := by
  intro K _ _ n
  have h : sup_height_over_rows (unit_vector_matrix (K := K) n) = 0 := by
    unfold sup_height_over_rows
    simp [sum_of_binary_function_is_zero]
  unfold height_bound_with_discriminant_height_and_lattice_definitions
  rw [h, add_zero]

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
