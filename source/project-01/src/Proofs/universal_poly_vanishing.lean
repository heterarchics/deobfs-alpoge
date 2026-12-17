import Proofs.diophantine_implication_chains
import Proofs.homogeneous_poly_lift_2
set_option autoImplicit false

namespace ideal_saturation_main_theorems.D
theorem universal_polynomial_system_from_vanishing_condition : extended_hypotheses_bundle → vanishing_on_dyadic_matrices_implies_zero → universal_polynomial_system_condition := by
  intro o exponent_phase N c d q
  obtain ⟨t, ψ, a, e, h⟩ := ideal_dimension_formula.universal_parametrization_main o.subst o.smooth o.move o.axiom_structure_exists_2 N c d q (coordinate_variable_embedding N d q) fun _ => rfl
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => ((h K).2 y).1⟩, exponent_phase N q, fun K _ _ O y w g γ m => ?_⟩, fun j => ideal_dimension_formula.hom _, fun K _ _ => ⟨(h K).1, fun y => ⟨((h K).2 y).2.1, fun γ => (((h K).2 y).2.2 γ).1⟩⟩⟩
  obtain ⟨u, hu⟩ := ideal_dimension_formula.vanishing_on_invertible_R_matrices O w m.1
  obtain ⟨v, ratio_le_sum_cross⟩ := ideal_dimension_formula.vanishing_on_invertible_R_matrices O w m.2
  exact (((h K).2 _).2.1 O).2 ((((h K).2 y).2.2 _).2 O u v hu ratio_le_sum_cross ((((h K).2 y).2.1 O).1 g))
end ideal_saturation_main_theorems.D
