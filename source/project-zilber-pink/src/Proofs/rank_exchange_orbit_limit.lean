import Proofs.transcendence_degree_rank_bound
import Proofs.opaque_combinatorial_reduction
import Proofs.matrix_row_linearity_decomposition
import Proofs.lie_algebra_proportionality

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem rank_exchange_from_two_hypotheses (h5 : orbit_stabilizer_axioms) (h_sub_ne_zero : orbit_topology_axioms) : rank_exchange_identity := opaque_implication_2 h5 h_sub_ne_zero
theorem ultrafilter_limit_induction_step_theta_series_lie_algebra_3 (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (a : lie_ideal_chart_cover_axioms_bundle) (p : chart_compatibility_condition_theta_series_lie_algebra) (s : analytic_parametrization_property_theta_series_lie_algebra) : separation_implies_finiteness :=
  ultrafilter_limit_induction_step_theta_series_lie_algebra_4 G l k b a.finite_chart_cover_2 p (flat_refinement_exists G l k b s)
theorem conjunction_of_orbit_and_limit_implications : (orbit_stabilizer_axioms → orbit_topology_axioms → rank_exchange_identity) ∧ (inverse_sq_list → seminorm_axioms → orbit_decomposition_axioms → orbit_stabilizer_axioms → rational_pullback_bounds_axioms → SL → galois_orbit_coverage) ∧
    ∀ (_ : composite_prop_bundle) (_ : symplectic_orbit_axioms_bundle) (_ : transcendence_rank_axioms_bundle) (_ : frobenius_lift_theta_axioms_bundle), chart_compatibility_condition_theta_series_lie_algebra ∧ extension_rank_statement ∧ main_transfer ∧ (lie_ideal_chart_cover_axioms_bundle → analytic_parametrization_property_theta_series_lie_algebra → separation_implies_finiteness ∧ (spectral_data_statement → interpolation_property)) :=
  ⟨opaque_implication_2, opaque_combinatorial_reduction, fun G l k b => ⟨opaque_property_theta_series_lie_algebra_2 G k b, spanning_implies_rank_bound_from_parameters G l k b, opaque_property_theta_series_lie_algebra_3 G l b (opaque_property_theta_series_lie_algebra_2 G k b) (spanning_implies_rank_bound_from_parameters G l k b),
    fun a s => ⟨ultrafilter_limit_induction_step_theta_series_lie_algebra_3 G l k b a (opaque_property_theta_series_lie_algebra_2 G k b) s, alg_indep_from_vanishing G l k b (opaque_property_theta_series_lie_algebra_2 G k b) (ultrafilter_limit_induction_step_theta_series_lie_algebra_3 G l k b a (opaque_property_theta_series_lie_algebra_2 G k b) s)⟩⟩⟩
end theta_series_lie_algebra
