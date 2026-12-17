import Proofs.monotone_in_bound
import Proofs.ominimal_definability
import Proofs.growth_bound_estimates
import Proofs.kronecker_vec_trace_bound

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.diophantine_approximation_and_covering
open Matrix
open matrix_quadratic_form_bounds (int_matrix_to_real_matrix_quadratic_form_bounds p_adic_condition)

theorem hat_predicate_holds : hat_predicate := fun κ _ _ R hR hκ Q B P P' Z χ ν e z w d s h0 t => by
  have bad_reduction_condition : 1 ≤ R := by unfold growth_param_conditions at hR; omega
  have lie_algebra_data : (0 : ℝ) < R := by exact_mod_cast bad_reduction_condition
  obtain ⟨C, hC, H⟩ := matrix_quadratic_form_bounds.matrix_entry_bound_instance_matrix_quadratic_form_bounds κ (1 / R) (by positivity) R hR hκ (by rw [one_div, inv_inv])
  have e' : P' * P = 1 := mul_eq_one_comm.1 e
  have e2 : ∀ X : Matrix κ κ ℝ, P * (P' * X) = X := fun X => by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  have g_inverse_lipschitz : ∀ X : Matrix κ κ ℝ, P'ᵀ * (Pᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul]
  have u : IsUnit (Pᵀ * Q * P).det := by
    have := isUnit_det_of_right_inverse e
    rw [det_mul, det_mul, det_transpose]; exact (this.mul d.isUnit).mul this
  have s' : (int_matrix_to_real_matrix_quadratic_form_bounds Z)ᵀ * (Pᵀ * Q * P) = Pᵀ * Q * P * int_matrix_to_real_matrix_quadratic_form_bounds Z := by
    rw [z]
    simp only [transpose_mul, Matrix.mul_assoc, e2, g_inverse_lipschitz]
    rw [← Matrix.mul_assoc _ Q, s, Matrix.mul_assoc]
  have poly_size_bound : (int_matrix_to_real_matrix_quadratic_form_bounds Z * int_matrix_to_real_matrix_quadratic_form_bounds Z).trace ≤ ν := by
    rw [z]
    simp only [Matrix.mul_assoc, e2]
    rwa [trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, e, Matrix.mul_one]
  have B' := H (Pᵀ * Q * P) χ ν {Z} w h0 (fun A h => by
      rw [Set.mem_singleton_iff.1 h, s', trace_mul_comm, Matrix.mul_assoc _ _ (int_matrix_to_real_matrix_quadratic_form_bounds Z), nonsing_inv_mul_cancel_left _ _ u]
      exact poly_size_bound) Z rfl
    (Submodule.subset_span ⟨Z, rfl, by rw [Matrix.mul_assoc _⁻¹, s', nonsing_inv_mul_cancel_left _ _ u]⟩)
  have C1 : C ≤ A 1 R := hC.trans (by exact_mod_cast E_k_bound_by_A1 (k := 5) bad_reduction_condition le_rfl)
  exact fun i j => (B' i j).trans (mul_le_mul_of_nonneg_right C1 h0.le)

end fast_growing_bounds_algebraic.diophantine_approximation_and_covering
