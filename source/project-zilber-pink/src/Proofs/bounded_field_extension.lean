import Proofs.bounded_field_degree_2
import Proofs.lie_algebra_weight_support

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.bounded_field_degree_framework
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining fast_growing_bounds_algebraic.Y
def bounded_extension_property_bounded_field_degree_framework [sc_extended_class] : Prop := ∀ {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} (s : filtration_structure_module_map_teichmuller_2.approx_condition_A) {K N} (g : matrix_degree_bounded.tale_data_structure C s.s K N) [FiniteDimensional ℚ K] {ζ : ℂ}, IsAlgebraic ℚ ζ →
  let S := (theta_function_properties_trace_identities_and_valuation_bounds C).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds s).tower_le_prod ((theta_function_properties_trace_identities_and_valuation_bounds g).tower_le_prod (theta_function_properties_trace_identities_and_valuation_bounds ζ)))
  root_system_parameters S (tower_10_pow_100 1) theta_function_properties_trace_identities_and_valuation_bounds fun n : ℕ => root_system_parameters S (tower_10_pow_100 1) theta_function_properties_trace_identities_and_valuation_bounds fun c : ℕ => ∃ r : Fin n → g.R,
    (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.is_pull_family x y E → C.monotone_predicate_le k y →
      C.bounded_growth_embeddings k y η → ∃ k' : H.vector_field_and_frame_conditions, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ bounded_rational_scaling (c * (η + 1)) (i.elim ζ (x ∘ r))
end fast_growing_bounds_algebraic.bounded_field_degree_framework
