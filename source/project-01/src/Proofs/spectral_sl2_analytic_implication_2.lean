import Proofs.manifold_chart_structure
import Proofs.complex_differentiability_criterion

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

theorem triple_hypothesis_implies_conclusion_spectral_sl2_analytic : complex_structure_axioms → clifford_module_axioms → derivative_identities_axioms → complex_differentiability_characterization := fun _ _ dl _ _ _ _ _ G => ⟨no_good_approximation_exists.energy_functional G dl, fun _ _ _ _ _ => no_good_approximation_exists.approximation_from_matrix_structure_homogeneous_approximation_4, fun _ _ => no_good_approximation_exists.valuation_bound_polynomial_eval_matrix_transcendence⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
