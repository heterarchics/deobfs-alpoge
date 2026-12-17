module
public import Proofs.weierstrass_linear_independence

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain

theorem main_theorem_12 (hS : sigma_four_converges_to_p_sq) (hT : main_chain_weierstrass)
    (hI : main_chain_cauchy_schwarz) (hF : main_chain_final) (hB : zmodp_eigenspace_cardinality) (hC : partition_existence_for_matrix_condition)
    (hBD : norm_bound_implication_chain_weierstrass_norm_bound_main_chain_2) (hCD : singleton_bound_implication_chain_weierstrass_norm_bound_main_chain_3) (hBC : orbit_property_implication_chain_weierstrass_norm_bound_main_chain_2) (intro_hypothesis_6 : matrix_orbit_property_implication_chain) :
    linear_independence_existence_chain := by
  intro kahler_diff_rank h_finrank_le_s p _ Λ A hp h_main_bound h_j_bound_2 h_rho_short
  have h_total_deg_zero := hF (hI kahler_diff_rank) (hT h_finrank_le_s hS)
  rcases h_j_bound_2 with ⟨ν, hν, rfl⟩ | ⟨J, left_kernel_of_one_minus_eps, rfl⟩
  · exact hBC h_total_deg_zero hB (hBD h_finrank_le_s hS) p Λ ν hp h_main_bound hν fun μ hμ h => h_rho_short μ hμ h
  · exact intro_hypothesis_6 h_total_deg_zero hC (hCD h_finrank_le_s hS) p Λ J hp h_main_bound left_kernel_of_one_minus_eps

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_norm_bound_main_chain
