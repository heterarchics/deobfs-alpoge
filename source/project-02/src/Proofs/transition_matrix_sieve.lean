module

public import Proofs.adjugate_truncation_surjectivity
import Proofs.indicator_matrix_submodule

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace sieve_approximation_bounds
open matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub
variable {k : ℕ}

def commutation_preserves_relation (e e' : ℕ) : Matrix (Fin e') (Fin e × Fin (e' - e + 1)) ℤ :=
  fun r p => poly_shift_matrix (X ^ (p.2 : ℕ)) e e' r p.1

def product_polynomial_sieve_approximation_bounds_3 (degree_shifted_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) : ℤ[X] := ∏ v, matrix_row_to_poly (degree_shifted_map v) 0 ^ (2 * R v)

section Field
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem sup_map_matrix_eq_iSup {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J] (t : J → Matrix κ ι K)
    (S : J → M.Sub ι) :
    ((matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod S).map (Matrix.of fun r p => t p.2 r p.1) : M.Sub κ) = ⨆ j, ((S j).map (t j) : M.Sub κ) := by
  refine le_antisymm ?_ (iSup_le fun j => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    have split : base_tag_true M.W (Matrix.of fun r (p : ι × J) => t p.2 r p.1) x =
        ∑ j, base_tag_true M.W (t j) fun i => x (i, j) := by
      funext r
      simp [mulVec_apply_x, Fintype.sum_prod_type_right]
    rw [split]
    exact Submodule.sum_mem _ fun j _ =>
      (le_iSup (fun j => ((S j).map (t j) : M.Sub κ)) j :) ⟨_, mem_sub_iSup.1 hx j, rfl⟩
  · have block : t j =
        (Matrix.of fun r (p : ι × J) => t p.2 r p.1) * (indicator_matrix_entropy_decomposition_determinant_2 K fun i : ι => (i, j)).transpose := by
      classical
      ext r i
      simp [Matrix.mul_apply, indicator_matrix_entropy_decomposition_determinant_2]
    rw [block, ← matroid_structure_entropy_decomposition_determinant_2.Sub.map_map_composition_hahn_series_coefficients_and_embeddings]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (sub_map_pi_le_iInf S j)

variable (D : matrix_step_function_data_structure M k) {degree_shifted_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem determinant_map_decomposition (e e' : ℕ) :
    D.depth_height_bound e e' = (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : Fin (e' - e + 1) => D.atom_collection e).map (matrix_map_int_to_ring K (commutation_preserves_relation e e')) := by
  rw [matrix_step_function_data_structure.depth_height_bound, ← sup_map_matrix_eq_iSup]
  congr 1
  ext r p
  simpa [commutation_preserves_relation] using (congrFun₂ (poly_fn_commutes_with_map (Int.castRingHom K) (X ^ (p.2 : ℕ)) e e') r p.1).symm

theorem polynomial_matrix_coefficient_identity (hg : ∀ v, D.g v = matrix_map_int_to_ring K (degree_shifted_map v)) (e e' : ℕ) :
    matrix_map_int_to_ring K (poly_shift_matrix (product_polynomial_sieve_approximation_bounds_3 degree_shifted_map D.R) e e') = poly_shift_matrix D.polynomial_product_over_places e e' := by
  refine (poly_fn_commutes_with_map (Int.castRingHom K) _ e e').trans (congrArg (poly_shift_matrix · e e') ?_)
  simp [product_polynomial_sieve_approximation_bounds_3, matrix_step_function_data_structure.polynomial_product_over_places, matrix_row_to_poly, hg, Polynomial.map_prod]

theorem step_bound_via_submodule [Infinite K] (hg : ∀ v, D.g v = matrix_map_int_to_ring K (degree_shifted_map v)) {p : ℤ × ℤ} (hp : ((p.1 : K), (p.2 : K)) ≠ 0)
    {j : ℕ} (hj : j < 2 * D.total_rank_sum) :
    (D.mk_step_function_data.ef (p.1, p.2)).step (D.total_rank_sum - j) =
      (((matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ => D.atom_collection (j + 1)).map (matrix_map_int_to_ring K (commutation_preserves_relation (j + 1) (j + 1 + 2 * D.total_rank_sum)))).reindex_T
        (matrix_map_int_to_ring K (poly_shift_matrix (product_polynomial_sieve_approximation_bounds_3 degree_shifted_map D.R) (j + 1) (j + 1 + 2 * D.total_rank_sum)))).map (matrix_map_int_to_ring K (pair_to_monomial_matrix p (j + 1))) := by
  have idx : D.top_index (D.total_rank_sum - j) = j + 1 := by
    rw [matrix_step_function_data_structure.top_index, show (D.total_rank_sum - j : ℝ) = ((D.total_rank_sum - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  rw [D.step_commutes_with_scaling_step_submodule_rank_defects, idx, D.bound_element_eval_nonzero_point _ hp, matrix_step_function_data_structure.bounded_submodule_family, min_eq_left (by omega), ← determinant_map_decomposition, polynomial_matrix_coefficient_identity D hg]
  exact congrArg (matroid_structure_entropy_decomposition_determinant_2.Sub.map · _) (pair_fn_commutes_with_map (Int.castRingHom K) p _).symm
end Field

theorem denominator_bound_transition (e e' : ℕ) : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (commutation_preserves_relation e e')) 1 := by
  intro r p
  simp only [commutation_preserves_relation, poly_shift_matrix, ← pow_add, coeff_X_pow, Matrix.map_apply]
  split_ifs <;> simp

theorem matrix_norm_bound_power_max (p : ℤ × ℤ) (j : ℕ) :
    matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (pair_to_monomial_matrix p (j + 1))) ((max p.1.natAbs p.2.natAbs : ℕ) ^ j) := by
  intro u i
  have nat : (pair_to_monomial_matrix p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
    rw [pair_to_monomial_matrix, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    refine (Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ p.2.natAbs) _)
      (Nat.pow_le_pow_left (le_max_right p.1.natAbs _) _)).trans_eq ?_
    rw [← pow_add, Nat.add_sub_cancel, Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)]
  simp only [Matrix.map_apply]
  rw [Rat.cast_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast nat

variable {A : adelic_structure} (E : adelic_structure.bounded_matrix_family A k)

theorem polynomial_coefficient_bound_sieve_approximation_bounds_3 (i : ℕ) : |(product_polynomial_sieve_approximation_bounds_3 E.degree_shifted_map E.R).coeff i| ≤ (2 * E.H) ^ (2 * E.total_rank_sum) := by
  have part : ∀ (s : Finset (Fin k)) (i : ℕ),
      |(∏ v ∈ s, matrix_row_to_poly (E.degree_shifted_map v) 0 ^ (2 * E.R v)).coeff i| ≤ (2 * E.H) ^ (2 * ∑ v ∈ s, E.R v) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      rw [Finset.prod_empty, coeff_one]
      split_ifs <;> simp
    | insert v s frame_derivative_formula ih =>
      intro i
      rw [Finset.prod_insert frame_derivative_formula, Finset.sum_insert frame_derivative_formula, mul_comm, mul_add, add_comm, pow_add]
      exact matrix_submodule_construction.coeff_bound_power_linear_factor ih (matrix_submodule_construction.matrix_coefficient_bound_height_and_prime_bounds E v 0 0) (matrix_submodule_construction.matrix_coefficient_bound_height_and_prime_bounds E v 0 1) _ i
  exact part Finset.univ i

theorem matrix_denominator_bound (e e' : ℕ) :
    matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (poly_shift_matrix (product_polynomial_sieve_approximation_bounds_3 E.degree_shifted_map E.R) e e')) ((2 * E.H) ^ (2 * E.total_rank_sum)) := by
  intro r i
  have int : |poly_shift_matrix (product_polynomial_sieve_approximation_bounds_3 E.degree_shifted_map E.R) e e' r i| ≤ (2 * E.H) ^ (2 * E.total_rank_sum) := by
    rw [poly_shift_matrix, coeff_mul_X_pow']
    split_ifs
    · exact polynomial_coefficient_bound_sieve_approximation_bounds_3 E _
    · rw [abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

end sieve_approximation_bounds
end entropy_decomposition_determinant
