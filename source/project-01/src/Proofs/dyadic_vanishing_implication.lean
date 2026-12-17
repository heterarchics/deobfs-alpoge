import Proofs.diophantine_implication_chains
import Proofs.homogeneous_poly_lift_2
import Proofs.valuation_diophantine_transfer
set_option autoImplicit false

namespace ideal_saturation_main_theorems.D
attribute [local irreducible] column_degree_d_exponent_finset reconstruct_from_coefficients_ideal_saturation_main_theorems matrix_substitution_polynomial in
theorem implication_chain_main_implication_chain_4_4 : base_hypotheses_bundle → vanishing_on_dyadic_matrices_implies_zero → rational_parametrization_with_matrix_identity := by
  intro o exponent_phase s N c d
  obtain ⟨t, ψ, k⟩ := complex_direction_in_slice.elim o.matrix_substitution_polynomial o.nullstellensatz_exists s N c d
  obtain ⟨a, e, h⟩ := ideal_dimension_formula.fiber_action_on_point o.matrix_substitution_polynomial o.logHeight_sum_bound o.smooth o.move o.valuation_gl_invariance s N c d
  refine ⟨t, ψ, a, ⟨⟨e, fun K _ _ y => (h K y).1⟩, exponent_phase N 1, fun K _ _ O y w g γ m => ?_⟩, fun K _ _ y => ⟨fun O => (k K O y).symm, fun γ => ((h K y).2 γ).1⟩⟩
  obtain ⟨u, hu⟩ := ideal_dimension_formula.vanishing_on_invertible_R_matrices O w m.1
  obtain ⟨v, ratio_le_sum_cross⟩ := ideal_dimension_formula.vanishing_on_invertible_R_matrices O w m.2
  exact (k K O _).1 (((h K y).2 _).2 O u v hu ratio_le_sum_cross ((k K O y).2 g))
end ideal_saturation_main_theorems.D
