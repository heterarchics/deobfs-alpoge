module
public import Proofs.elliptic_curve_height_2

@[expose] public section

namespace valuation_height_bounds_4

def composite_prop_definition_valuation_height_bounds_5 : Prop :=
  canonical_height_convergence → height_naive_approximation_bound → height_torsion_characterization → height_lower_bound_non_torsion → canonical_height_lower_bound_log_max_valuation_height_bounds_5_3

theorem canonical_height_lower_bound_under_hypotheses (hL : canonical_height_convergence) (h : composite_prop_definition_valuation_height_bounds_5) :
    final_step_to_main :=
  fun hC morphism_evaluation_at_points h_intro_vars ↦ h hL hC morphism_evaluation_at_points h_intro_vars

end valuation_height_bounds_4
