import Proofs.height_bound_restatements
import Proofs.height_torsion_conjecture
import Proofs.tower_inequality_height_bound

namespace modular_forms_core

theorem main_result_24 {a e b : ℕ} (h : elliptic_curve_torsion_height.multivariate_polynomial_homogeneous (diophantine_approximation_height_bounds.sub_fin_succ 2 a) (2 ^ e)) (h₁ : 9 ≤ e) (h₂ : e ≤ a)
    (h₃ : a + e + 36 ≤ b) : elliptic_curve_torsion_height.torsion_distribution_bound (2 ^ 2 ^ b) := mono (main_conjecture_result _ _ h) (k_log_bound_by_lift h₁ h₂ h₃)

theorem tower_divisibility_20 : elliptic_curve_torsion_height.torsion_distribution_bound (2 ^ 2 ^ 2 ^ 20) :=
  main_result_24 (height_bound_from_valuation_sum (bounded_height_framework.algebraic_number_theory_minkowski.main_estimates_and_descent.height_bound_results_restated.result_as_height_bound_results_restated_3 10)) (by norm_num) (by norm_num) (by norm_num)

end modular_forms_core
