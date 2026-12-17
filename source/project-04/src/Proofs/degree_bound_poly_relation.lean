import Proofs.bounded_degree_family_2
import Proofs.height_valuation_bounds_3
set_option autoImplicit false
namespace transcendence_main_conjectures.height_valuation_bounds.V
theorem reversed_filtration (degree_bound_from_height_valuation_height_degree_bound : transcendence_main_conjectures.degree_bound_from_height_transcendence_main_conjectures) : transcendence_main_conjectures.V.polynomial_relation_property_bounded_degree_family_properties := ⟨_, fun _ => build_step_result rfl, fun _ _ _ _ _ _ _ _ _ _ _ ⟨n, hz, hs, _, top, _, phi_is_nonzero, h⟩ hu ⟨_, combined_map_first_component, h'⟩ =>
  let ⟨p, θ, χ, p0, d, t, ⟨g, degree_bound_s, a, b⟩, e⟩ := main_transcendence_basis_transfer degree_bound_from_height_valuation_height_degree_bound n hz hs top phi_is_nonzero (height_valuation_characterization.1 h).1 ((height_valuation_characterization.1 h).2 0) hu combined_map_first_component (height_valuation_characterization.1 h').1 (height_valuation_characterization.1 h').2 rfl
  ⟨p, θ, χ, p0, d.trans (Nat.le_add_right _ _), t, ⟨g, degree_bound_s, height_valuation_characterization.2 ⟨a.mono (Nat.le_add_left _ _), fun i => (b i).mono (Nat.le_add_left _ _)⟩⟩, e⟩⟩
end transcendence_main_conjectures.height_valuation_bounds.V
