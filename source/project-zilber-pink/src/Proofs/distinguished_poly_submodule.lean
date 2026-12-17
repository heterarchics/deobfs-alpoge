module

public import Proofs.adjugate_matrix_submodule
import Proofs.indicator_matrix_lattice

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace sieve_approximation_bounds
open matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub
variable {k : ℕ}

def integral_scaling_preserves_relation (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => poly_coeff_matrix_matrix_step_filtration_foundations (X ^ (p.2 : ℕ)) e e' r p.1

def prod_matrix_entry_pow (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] :=
  ∏ v, matrix_row_to_poly (parameterized_level_map v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem sub_module_map_sup_comm {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) =
      ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  classical
  have h : ∀ j, (Matrix.of fun r p => t p.2 r p.1 : Matrix κ (ι × J) K) *
      (indicator_matrix_entropy_decomposition_determinant_3 K fun i : ι => (i, j)).transpose = t j :=
    fun j => Matrix.ext fun r i => by simp [Matrix.mul_apply, indicator_matrix_entropy_decomposition_determinant_3]
  refine le_antisymm (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 ?_) (iSup_le fun j => ?_)
  · rw [eq_inf_preimage]
    refine inf_preimage_le_of_partition _ _ (sum_indicator_transpose_mul_eq_one K ι J) fun j => matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h]
    exact le_iSup_of_le j le_rfl
  · rw [← h, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (map_pairing_le S j)
variable (D : matrix_step_function_data_structure M k) {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem distinguished_poly_decomposition (e e' : ℕ) :
    D.shifted_supremum_submodule e e' = (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (e' - e + 1) => D.atom_collection e).map (matrix_map_int_to_ring K (integral_scaling_preserves_relation e e')) := by
  rw [matrix_step_function_data_structure.shifted_supremum_submodule, ← sub_module_map_sup_comm]
  congr 1
  ext
  simp [integral_scaling_preserves_relation, poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, coeff_X_pow, apply_ite]
theorem g_map_compatibility (hg : ∀ v, D.g v = matrix_map_int_to_ring K (parameterized_level_map v)) (e e' : ℕ) :
    matrix_map_int_to_ring K (poly_coeff_matrix_matrix_step_filtration_foundations (prod_matrix_entry_pow parameterized_level_map D.R) e e') = poly_coeff_matrix_matrix_step_filtration_foundations D.product_degree_multiplicative e e' := by
  have h : (prod_matrix_entry_pow parameterized_level_map D.R).map (Int.castRingHom K) = D.product_degree_multiplicative := by
    simp [prod_matrix_entry_pow, matrix_step_function_data_structure.product_degree_multiplicative, matrix_row_to_poly, Polynomial.map_prod, hg]
  ext r i
  simp only [matrix_map_int_to_ring, Matrix.map_apply, poly_coeff_matrix_matrix_step_filtration_foundations, ← h, coeff_mul_X_pow', Polynomial.coeff_map]
  split_ifs <;> simp
theorem step_valuation_identity [Infinite K] (hg : ∀ v, D.g v = matrix_map_int_to_ring K (parameterized_level_map v)) {p : ℤ × ℤ}
    (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.is_real_vector) :
    (D.prime_power_vanishing.box_sum_over_finite_set (p.1, p.2)).step (D.is_real_vector - j) =
      (((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ => D.atom_collection (j + 1)).map (matrix_map_int_to_ring K (integral_scaling_preserves_relation (j + 1) (j + 1 + 2 * D.is_real_vector)))).preimage_2
        (matrix_map_int_to_ring K (poly_coeff_matrix_matrix_step_filtration_foundations (prod_matrix_entry_pow parameterized_level_map D.R) (j + 1) (j + 1 + 2 * D.is_real_vector)))).map
          (matrix_map_int_to_ring K (row_vector_from_pair p (j + 1))) := by
  have he : row_vector_from_pair ((p.1 : K), (p.2 : K)) (j + 1) = matrix_map_int_to_ring K (row_vector_from_pair p (j + 1)) := by
    ext; simp [row_vector_from_pair]
  have hi : D.property_R_monotone_with_params (D.is_real_vector - j) = j + 1 := by
    rw [matrix_step_function_data_structure.property_R_monotone_with_params, Int.ceil_sub_natCast, Int.ceil_natCast]; omega
  rw [D.step_of_eval_map_decomposition, hi, D.div_pow_map_eq_map _ hp, matrix_step_function_data_structure.full_convolution_bound,
    min_eq_left (by omega), distinguished_poly_decomposition, g_map_compatibility D hg, he]
end Field

theorem denominator_bound_shift (e e' : ℕ) : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (integral_scaling_preserves_relation e e')) 1 := by
  intro r c
  simp only [matrix_map_int_to_ring, Matrix.map_apply, integral_scaling_preserves_relation, poly_coeff_matrix_matrix_step_filtration_foundations, ← pow_add, coeff_X_pow]
  split_ifs <;> simp
theorem lattice_point_in_scaled_ball (p : ℤ × ℤ) (j : ℕ) :
    matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (row_vector_from_pair p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro r i
  have hi := i.2
  have h : p.1.natAbs ^ (i : ℕ) * p.2.natAbs ^ (j + 1 - 1 - i) ≤ max p.1.natAbs p.2.natAbs ^ j :=
    (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _)
      (Nat.pow_le_pow_left (le_max_right _ _) _)).trans_eq (by rw [← pow_add]; congr 1; omega)
  simp only [matrix_map_int_to_ring, Matrix.map_apply, row_vector_from_pair]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, ← Int.cast_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
    ← Nat.cast_natAbs]
  exact_mod_cast h
variable {A : matroid_structure_entropy_decomposition_determinant_3} (E : matroid_structure_entropy_decomposition_determinant_3.bounded_matrix_family A k)

theorem coeff_bound_product_poly (i : ℕ) :
    |(prod_matrix_entry_pow E.parameterized_level_map E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.is_real_vector) := by
  have hH : ∀ v a b, |E.parameterized_level_map v a b| ≤ E.H := fun v a b => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.parameterized_level_map v q.1 q.2).natAbs)
      (Finset.mem_univ (a, b))).trans (E.bound v)
  have key : ∀ s : Finset (Fin k), ∀ i, |(∏ v ∈ s, matrix_row_to_poly (E.parameterized_level_map v) 0 ^ (2 * E.R v)).coeff i| ≤
      (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro i; simp [coeff_one]; split_ifs <;> simp
    | insert a s ha ih =>
      intro i
      rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, mul_add, pow_add,
        mul_comm ((2 * _) ^ _)]
      exact matrix_submodule_construction.coeff_bound_linear_power ih (hH a 0 0) (hH a 0 1) _ i
  exact key _ i
theorem denominator_bound_height (e e' : ℕ) :
    matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (poly_coeff_matrix_matrix_step_filtration_foundations (prod_matrix_entry_pow E.parameterized_level_map E.R) e e')) ((2 * E.H) ^ (2 * E.is_real_vector)) := by
  intro r c
  simp only [matrix_map_int_to_ring, Matrix.map_apply, poly_coeff_matrix_matrix_step_filtration_foundations, coeff_mul_X_pow']
  split_ifs
  · exact_mod_cast coeff_bound_product_poly E _
  · simp
end sieve_approximation_bounds
end entropy_decomposition_determinant
