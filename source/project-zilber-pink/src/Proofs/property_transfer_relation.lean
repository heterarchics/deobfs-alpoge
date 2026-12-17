import Proofs.subvariety_transcendence_framework
import Proofs.iterate_growth_monotonicity

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.iterate_growth_monotonicity
variable {F G : Sc}
theorem linear_map_lift (h : separable_property F G) (lin : bounded_coefficient_growth F) (at_5 : separable_element F) : bounded_by_power_of_scheme G := growth_implies_property_G h.1 h.2 lin at_5
theorem linear_form_in_ideal (aut : matrix_quadratic_form_bounds.F.structural_axioms) (h : separable_property F G) (lin : bounded_coefficient_growth F) (zmod_multiplication_identity : lie_bound_existence F) (tor : existence_x F) : coefficient_valuation_transfer G :=
  torus_property_from_growth aut h.1 h.2 lin (fun R n M l x b c => (zmod_multiplication_identity R (Fin n) b ((Fintype.card_fin n).trans_le c)).2 M l x) tor
end fast_growing_bounds_algebraic.basis_existence_decomposition.iterate_growth_monotonicity
