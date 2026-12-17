import Proofs.bounded_alg_independence
import Proofs.good_model_mobius_branch

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_parameter_class
open MvPolynomial

namespace companion_matrix_and_content_bounds

theorem grade_additivity_sum {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g Q) :
    main_estimates_and_descent (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
      (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.subadditivity_of_complexity P Q
  have h' : bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs P + bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.mv_polynomial_coefficient_sum_abs
    omega
  exact h.trans h'

theorem valuation_mul_mem {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P)
    (hQ : main_estimates_and_descent g' Q) :
    main_estimates_and_descent (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (bounded_height_framework.height_bound_implications.algebraic_height_bounds_4.content_submultiplicative P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem height_le_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end companion_matrix_and_content_bounds

end bounded_height_framework.V.algebraic_independence_bounding.size_parameter_class
