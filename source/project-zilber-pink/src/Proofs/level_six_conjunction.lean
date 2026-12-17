import Proofs.siegel_parabolic_covering_4
import Proofs.siegel_parabolic_decomp
import Proofs.matrix_cover_decomp

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open matrix_quadratic_form_bounds Matrix MvPolynomial good_triples_height good_triples_height.siegel_parabolic_covering
open approximation_growth_bounds (growth_param_conditions E iterated_power_tower_bounded_height_finiteness Le E_add_cancel E_monotone E_mono_left E_geq_R_monotone_lower_bound le_R_implies_le_E le_one_of_le_enum)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem good_implies_target (G : composite_prop_bundle) (l : symplectic_orbit_axioms_bundle) (k : transcendence_rank_axioms_bundle) (b : frobenius_lift_theta_axioms_bundle) (main_bounded_result : main_conjecture_unfolded) (go : main_prop_statement_good_triples_height) (al : spectral_and_dimension_conditions 6) (mu' : existence_of_symmetric_decomposition_theta_series_lie_algebra 6)
    (z : instantiated_finiteness_property) : main_theorem_matrix_variety ∧ main_theorem_lie_variety :=
  have sp : sl2_decomposition_existence := fun g M h r 𝔲 D => (al g M h r 𝔲 D).1
  ⟨main_result_under_opaque_hypotheses_siegel_parabolic_covering G l k b main_bounded_result go sp z, sufficient_hypotheses_imply_main_result G l k b main_bounded_result go sp mu' z⟩
end theta_series_lie_algebra.siegel_parabolic_covering
