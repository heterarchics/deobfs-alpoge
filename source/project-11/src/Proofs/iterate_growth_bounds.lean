import Proofs.separation_variable_elimination
import Proofs.linearization_evaluation
import Proofs.hilbert_irreducibility_growth

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
open Fintype (card)

namespace iterate_growth_bounds_2

theorem iterate_growth_bound_iterate_growth_bounds_3 (h : ℕ) :
    ∀ k : ℕ, 16 * (minimal_poly_height_bounds.vandermonde_main_results.maps_condition.bound_sq^[k] h + 1) ≤ (16 * (h + 1)) ^ 2 ^ k
  | 0 => by rw [Function.iterate_zero, id, pow_zero, pow_one]
  | k + 1 => by
    have ih := iterate_growth_bound_iterate_growth_bounds_3 h k
    rw [Function.iterate_succ_apply', pow_succ 2 k, pow_mul]
    generalize minimal_poly_height_bounds.vandermonde_main_results.maps_condition.bound_sq^[k] h = a at ih ⊢
    generalize (16 * (h + 1)) ^ 2 ^ k = P at ih ⊢
    unfold minimal_poly_height_bounds.vandermonde_main_results.maps_condition.bound_sq
    calc 16 * ((4 * a + 1) ^ 2 + 1) ≤ (16 * (a + 1)) ^ 2 := by nlinarith
      _ ≤ P ^ 2 := Nat.pow_le_pow_left ih 2

theorem iterate_bounded_by_target {d g : ℕ} (hd : d ≤ g) :
    minimal_poly_height_bounds.vandermonde_main_results.maps_condition.bound_sq^[d] (2 * g + 1) ≤ tower_bound_variable_elimination_step_group (2 * g + 1) := by
  have h₁ := iterate_growth_bound_iterate_growth_bounds_3 (2 * g + 1) d
  have h₂ : 16 * (2 * g + 1 + 1) ≤ (8 * (2 * g + 1 + 1)) ^ 2 := by nlinarith
  have h₃ : 2 ^ (d + 1) ≤ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold tower_bound_variable_elimination_step_group
  calc minimal_poly_height_bounds.vandermonde_main_results.maps_condition.bound_sq^[d] (2 * g + 1) ≤
        16 * (minimal_poly_height_bounds.vandermonde_main_results.maps_condition.bound_sq^[d] (2 * g + 1) + 1) := by omega
    _ ≤ (16 * (2 * g + 1 + 1)) ^ 2 ^ d := h₁
    _ ≤ ((8 * (2 * g + 1 + 1)) ^ 2) ^ 2 ^ d := Nat.pow_le_pow_left h₂ _
    _ = (8 * (2 * g + 1 + 1)) ^ 2 ^ (d + 1) := by
      rw [← pow_mul, pow_succ 2 d, Nat.mul_comm 2 (2 ^ d)]
    _ ≤ (8 * (2 * g + 1 + 1)) ^ 2 ^ (2 * g + 1) := Nat.pow_le_pow_right (by omega) h₃

end iterate_growth_bounds_2

theorem main_iteration_result : iterate_growth_bounds_2 := by
  intro f_is_additive roots g d σ _ x hd hx
  have hH : main_estimates_and_descent (2 * g + 1) (minimal_poly_height_bounds.vandermonde_main_results.lift_transfer_condition.linearization_polynomial x) :=
    minimal_poly_height_bounds.vandermonde_main_results.lift_transfer_condition.height_bound_monotonicity_resultant_height_bounds_2 f_is_additive
        (by omega) (minimal_poly_height_bounds.vandermonde_main_results.lift_transfer_condition.linearization_degree_bound f_is_additive x hx)
  obtain ⟨R, hR, complex_sign_to_zmod2⟩ := minimal_poly_height_bounds.vandermonde_main_results.maps_condition.hilbert_irreducibility_main_hilbert_irreducibility_growth f_is_additive roots d (2 * g
      + 1) d
      (σ ⊕ Fin d)
    Sum.inr (minimal_poly_height_bounds.vandermonde_main_results.lift_transfer_condition.linearization_polynomial x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, co_intertwining, -⟩ :=
      f_is_additive σ (Fin d) (minimal_poly_height_bounds.vandermonde_main_results.maps_condition.bound_sq^[d] (2 * g + 1)) 0 0 0
    exact minimal_poly_height_bounds.vandermonde_main_results.lift_transfer_condition.height_bound_monotonicity_resultant_height_bounds_2 f_is_additive (iterate_growth_bounds_2.iterate_bounded_by_target
        (by omega))
        (co_intertwining R hR α)
  · have hy : (Sum.elim X (C ∘ fst_divisor_height z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
        fst_divisor_height (C ∘ z) := by
      rw [minimal_poly_height_bounds.vandermonde_main_results.lift_transfer_condition.evaluation_map_commutes_with_hom]; rfl
    have h := complex_sign_to_zmod2 (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ fst_divisor_height z)) hy
    rw [minimal_poly_height_bounds.vandermonde_main_results.lift_transfer_condition.aeval_sum_elim_decomposition] at h
    simp only [minimal_poly_height_bounds.vandermonde_main_results.lift_transfer_condition.linearization_aeval_expansion] at h
    rw [← h, coeff_map]
    rfl

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
