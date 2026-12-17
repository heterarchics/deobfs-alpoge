import Proofs.analytic_independent_extension
import Proofs.alg_indep_poly_root

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.analytic_independent_extension
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem subfield_bounded_degree_evaluation (c0 : matrix_quadratic_form_bounds.good_uniformization_hypotheses.eigenvalue_bound_set) (K : Subfield ℂ) : big_o_submodule K := by
  intro κ _ N x j hind halg
  exact theta_series_lie_algebra.lie_adjoint_and_bilinear_forms.ideal_saturation_main_theorems.analytic_extension_preserves_relations (a := fun i => x (j i)) c0 x j (fun _ => rfl) hind
    (theta_series_lie_algebra.lie_adjoint_and_bilinear_forms.ideal_saturation_main_theorems.dependent_element_satisfies_polynomial_analytic_germ_polynomial_evaluation hind x fun k h => (hind.option_iff_transcendental (x k)).1 h (halg k))

theorem chain_of_six_hypotheses_implies_conclusion : composite_prop_bundle → symplectic_orbit_axioms_bundle → transcendence_rank_axioms_bundle → frobenius_lift_theta_axioms_bundle → lie_ideal_chart_cover_axioms_bundle → theta_series_lie_algebra.chart_compatibility_condition_theta_series_lie_algebra → theta_series_lie_algebra.analytic_parametrization_property_theta_series_lie_algebra :=
  fun G L K B _ _ => construction_analytic_independent_extension (subfield_bounded_degree_evaluation G.c0 _) L K B

end theta_series_lie_algebra.analytic_independent_extension
