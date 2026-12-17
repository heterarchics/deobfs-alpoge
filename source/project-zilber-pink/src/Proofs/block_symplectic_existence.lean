import Proofs.symplectic_intertwining
import Proofs.growth_bound_predicates_2
import Proofs.bounded_complexity_conjecture
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
open Matrix matrix_quadratic_form_bounds
open matrix_determinant_diophantine_approximation (transformed_trace_formula data_structure_height_bounds_and_theta_series_approximation monic_polynomial_separation bounded_isometry_decomposition_matrix_determinant_diophantine_approximation)
variable {κ ι ν μ R R' : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [CommRing R] [CommRing R'] {g g' m N N' : ℕ}
section
variable {Ψ M M' A A' E E' : Matrix κ κ R} {S T : Matrix (fin_g_coproduct g) κ R} {S' T' : Matrix κ (fin_g_coproduct g) R} {φ φ' : matrix_over g R}
variable (F : symplectic_change_of_basis Ψ E S S') (F' : symplectic_change_of_basis Ψ E' T T')
include F
include F'
end
theorem block_matrix_symplectic_existence (h : bounded_isometry_decomposition_matrix_determinant_diophantine_approximation) (m : ℕ) : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.root_system_parameters (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds m) (fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.tower_10_pow_100 9) fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.theta_function_properties_trace_identities_and_valuation_bounds fun (c : ℕ) => ∀ (ψ e : sq_matrix m ℚ) g g' B, ψᵀ = -ψ → ψ.det ≠ 0 → data_structure_height_bounds_and_theta_series_approximation B ψ → data_structure_height_bounds_and_theta_series_approximation B ψ⁻¹ → data_structure_height_bounds_and_theta_series_approximation B e → e * e = e →
    adjoint_pair_integral_symplectic_embedding ψ e e → e.rank = 2 * g → ∃ S S', symplectic_change_of_basis (g := g + g') (fromBlocks ψ 0 0 (-J (Fin g') ℚ)) (fromBlocks e 0 0 1) S S' ∧
      data_structure_height_bounds_and_theta_series_approximation ((B + 2) ^ c) S ∧ data_structure_height_bounds_and_theta_series_approximation ((B + 2) ^ c) S' := (h m).compose_bounded_search_witness fun c h ψ e g g' B s d b b' b'' i j r => by
  obtain ⟨σ, σ', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := h (-ψ) e g B (by rw [transpose_neg, s]) (s ▸ (det_transpose ψ).trans_ne d)
    (b.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 i j⟩)
    (by rw [← s, ← transpose_nonsing_inv]; exact b'.imp fun _ k => ⟨k.1, k.2.1, fun i j => k.2.2 j i⟩) b'' i
    (by rw [mul_neg, neg_mul, j]) r
  have matrix_right_inverse : σ'ᵀ * ψ = -(J (Fin g) ℚ * σ) := by
    rw [← a3, Matrix.mul_assoc, a2, Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc, ← j, ← Matrix.mul_assoc, ← transpose_mul,
      ← a2, Matrix.mul_assoc, a1, Matrix.mul_one]
  have matrix_left_inverse : σᵀ * J (Fin g) ℚ = -(ψ * σ') := by simpa [s] using (congrArg transpose matrix_right_inverse).symm
  let P : fin_g_coproduct (g + g') ≃ fin_g_coproduct g ⊕ fin_g_coproduct g' := (finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
  have h_l_times_q_pow : J (Fin (g + g')) ℚ = (fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ)).submatrix P P := Matrix.ext (by
    rintro (a | a) (b | b) <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;> obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
      simp [P, J, one_apply, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right])
  have l1 : (fromBlocks σ' 0 0 (1 : matrix_over g' ℚ))ᵀ * fromBlocks ψ 0 0 (-J (Fin g') ℚ) =
      -(fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) * fromBlocks σ 0 0 (1 : matrix_over g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, matrix_right_inverse]
  have choice_q_H_pi_bound : (fromBlocks σ 0 0 (1 : matrix_over g' ℚ))ᵀ * fromBlocks (J (Fin g) ℚ) 0 0 (J (Fin g') ℚ) =
      -(fromBlocks ψ 0 0 (-J (Fin g') ℚ) * fromBlocks σ' 0 0 (1 : matrix_over g' ℚ)) := by
    simp [fromBlocks_transpose, fromBlocks_multiply, fromBlocks_neg, matrix_left_inverse]
  refine ⟨(fromBlocks σ 0 0 1).submatrix P id, (fromBlocks σ' 0 0 1).submatrix id P, ⟨?_, ?_, ?_, ?_⟩,
    (integral_matrix_block_diagonal a_le_t_minus_invR_times_J_with_Q integer_matrix_one).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩, (integral_matrix_block_diagonal ackermann_bound_by_A integer_matrix_one).imp fun _ k => ⟨k.1, k.2.1, fun _ _ => k.2.2 _ _⟩⟩
  · exact (submatrix_mul_equiv _ _ _ (.refl _) _).trans (by simp [fromBlocks_multiply, a1])
  · simp [fromBlocks_multiply, a2]
  · rw [h_l_times_q_pow, submatrix_mul_equiv]
    exact congrArg (submatrix · P id) l1
  · rw [h_l_times_q_pow, transpose_submatrix, submatrix_mul_equiv]
    exact congrArg (submatrix · id P) choice_q_H_pi_bound
end almost_complex_lattice_automorphic.descent_approximation_framework.symplectic_intertwining
