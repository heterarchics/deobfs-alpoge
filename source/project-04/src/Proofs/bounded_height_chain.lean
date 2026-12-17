module
public import Proofs.weierstrass_torsion_height_bounds

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds

theorem bounded_height_chain_conclusion (h₁ : field_embedding_height_bound) (h₂ : multivariate_height_bound_weierstrass_torsion_height_bounds_3)
    (h₃ : place_product_formulas) (h₄ : twist_point_map_valuation) (h₅ : lattice_torsion_implication)
    (h₆ : torsion_preservation_lattice) (h₇ : bounded_height_chain) (h₈ : weierstrass_p_lattice_properties)
    (h₉ : period_bound_implication_weierstrass_torsion_height_bounds_3) (h₁₀ : main_conclusion_implication_weierstrass_torsion_height_bounds) : weierstrass_torsion_coordinate_bound_chain_b := by
  intro g_norm_bound hSP h_admissibility_2 h_mem_t_4 h_torsion_bound_2
  have hW := h₅ g_norm_bound
  exact h₁₀ h₁ h₂ h₃ (h₇ (h₆ hW) (h₄ h_mem_t_4) h_torsion_bound_2) (h₉ hSP h_admissibility_2 h_torsion_bound_2 hW (h₈ g_norm_bound))

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds
