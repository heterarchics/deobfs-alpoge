import Proofs.good_valuation_transfer
import Proofs.jacobian_determinant
import Proofs.wronskian_transcendence_2

set_option autoImplicit false

theorem ideal_saturation_main_theorems.B.bounded_cardinality.psi_bot_comap : ideal_saturation_main_theorems.B.bounded_cardinality.mollifier_structure_smooth_mollification := by
  intro k L A _ _ _ _ _ _ σ P β j z φ w h1 h2 z0 kronecker_delta_index h Q elliptic_curve_axioms
  obtain ⟨s, f, f1, f2⟩ := ideal_saturation_main_theorems.derivation_wronskian_transcendence.scaled_polynomial h1 h2 Q
  exact (mul_eq_zero.1 ((f2 ℂ _ w kronecker_delta_index).trans (h f _ f1 ((f2 L _ z z0).symm.trans (mul_eq_zero_of_left elliptic_curve_axioms _))))).resolve_right (pow_ne_zero _ kronecker_delta_index)

theorem ideal_saturation_main_theorems.B.implication_chain_2_2 : ideal_saturation_main_theorems.B.ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → ideal_saturation_main_theorems.B.bounded_integral_family_bilinear_form_shift_operator → ideal_saturation_main_theorems.B.conditional_bounded_valuation_property_prop := fun o => ideal_saturation_main_theorems.B.bounded_cardinality.index_type_constructor o.prop_finite_descent o.derivation_axioms_2 o.cone_finite_set_vanishing o.local_ring_unit_property_2 o.cramer ideal_saturation_main_theorems.B.bounded_cardinality.psi_bot_comap
