import Proofs.local_height_descent_bounds
import Proofs.resultant_ring_map
import Proofs.coeff_vector_degree_bound
import Proofs.companion_matrix_inverse_2

open Polynomial Matrix

namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent

open entropy_decomposition_determinant.matrix_step_filtration_foundations

private theorem matrix_recurrence_identity_main_estimates_and_descent {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) (α β : R) (e : ℕ) :
    left_J_negation g (e + 1) * bidiagonal_matrix α β e =
      bidiagonal_matrix (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * left_J_negation g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) = C α * matrix_row_to_poly g 0 + C β * matrix_row_to_poly g 1 := by
    simp only [matrix_row_to_poly, map_add, map_mul]
    ring
  ext i j
  have hc : (poly_coeff_matrix_matrix_step_filtration_foundations (C α * matrix_row_to_poly g 0 + C β * matrix_row_to_poly g 1) e (e + 1) * left_J_negation g e) i j =
      (poly_coeff_matrix_matrix_step_filtration_foundations (C α * matrix_row_to_poly g 0 + C β * matrix_row_to_poly g 1) e (e + 1) *ᵥ
        charpoly_coeff_vector_truncation.compose_single e (matrix_row_to_poly g 0 ^ (j : ℕ) * matrix_row_to_poly g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [linear_poly_trunc_eq (α * g 0 0 + β * g 1 0), hl, hc,
    charpoly_coeff_vector_truncation.matrix_vec_mul_poly_product _ (charpoly_coeff_vector_truncation.monomial_product_degree_lt g j), matrix_mul_col_add_vec_eq]
  simp only [left_J_negation, charpoly_coeff_vector_truncation.compose_single, Fin.val_succ, Fin.val_castSucc, h₁, h₂, ← coeff_mul_C, ← coeff_add]
  exact congrArg (coeff · i) (by ring)

theorem matrix_factorization_existence_main : matrix_factorization_existence_main_estimates_and_descent := by
  intro R _ s Q h_s_q_le_eta
  obtain ⟨u, v, huv⟩ := h_s_q_le_eta
  refine ⟨fun e => left_J_negation !![v, s; -u, Q] e, fun e => left_J_negation !![Q, -s; u, v] e, fun e => ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← mul_anti, hg, matrix_fn_identity]
  · rw [matrix_map_vec_mul]
    simp
  · rw [matrix_recurrence_identity_main_estimates_and_descent]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
