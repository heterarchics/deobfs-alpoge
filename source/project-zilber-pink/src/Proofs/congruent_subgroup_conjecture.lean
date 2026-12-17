import Proofs.conditional_proposition

set_option autoImplicit false
namespace conjecture_subgroup_implication
open theta_series_lie_algebra

def main_conjecture_counting_statement : Prop := main_counting_statement holds_free_lattice_evaluation
def combined_hypotheses_zeta_frobenius_hypotheses_2 : Prop := main_congruent_subgroup_property ∧ main_theorem_statement_theta_series_lie_algebra
theorem main_theorem_27 (s : galois_orbit_coverage) (group_k_property_2 : main_transfer) (ind : interpolation_property) (main_result_siegel_parabolic_covering_2 : implication_to_theta_series_lie_algebra_2) (opaque_main_result_conditional : siegel_parabolic_covering.conditional_proposition) (a : main_conjecture_counting_statement) : combined_hypotheses_zeta_frobenius_hypotheses_2 :=
  have z := group_k_property_2 _ s (ind _ s a)
  ⟨main_result_siegel_parabolic_covering_2 z, opaque_main_result_conditional z⟩
end conjecture_subgroup_implication
