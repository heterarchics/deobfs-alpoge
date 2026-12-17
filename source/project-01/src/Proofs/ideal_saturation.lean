import Proofs.diophantine_axiom_framework
import Proofs.derivation_kodaira_decomposition
set_option autoImplicit false
open MvPolynomial
namespace ideal_saturation_main_theorems
theorem implies_ideal_saturation_main_theorems_2 : polynomial_action_properties → matrix_conjugation_decomposition := fun lower_half_digit s N _ k _ _ F Y _ hY => by
  obtain ⟨g, y, Z, morphism_evaluation_at_points, cm, e⟩ := analytic_homogeneous_polynomial_framework.split Y
  have h0 : matrix_differential_operator_ideal_saturation_main_theorems (Matrix.diagonal y + Z) (matrix_substitution_polynomial g.val F) = 0 := by
    rw [(lower_half_digit s N k F).2.2.2.2.2.2.2.1, ← e, hY, matrix_substitution_polynomial, map_zero]
  have := analytic_homogeneous_polynomial_framework.both y Z morphism_evaluation_at_points cm (matrix_substitution_polynomial g.val F) h0
  exact ⟨g, y, Z, morphism_evaluation_at_points, e, this⟩
end ideal_saturation_main_theorems
