import Proofs.hensel_dvr_implications
import Proofs.bounded_holomorphic_subalgebra
import Proofs.hahn_series_puiseux_expansion
import Proofs.laurent_aeval_chain_rule
import Proofs.laurent_series_ring_hom
import Proofs.laurent_series_derivative_4

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

theorem holds_diophantine_approximation_main_7 : pair_step_bound_implies_hensel_subalgebra := by
  intro cells δ R _ G hG
  refine ⟨power_series_hahn_embedding.homogeneous_poly_puiseux_expansion δ G hG, fun x X ρ hX => ⟨fun y => bounded_holomorphic_subalgebra.membership_iff_predicate X y,
    fun R' _ φ => laurent_series_map_coefficients.relation_preserved_under_map_laurent_series_map_coefficients hX R' φ, fun μ Φ hΦ => laurent_series_map_coefficients.vandermonde_map_and_relation_under_alg_equiv hX hΦ,
    fun M c G' hG' => smooth_approximation_tools_2.hensel_laurent_derivatives.linear_map_laurent_valuation.gl_conjugation_preserves_valuation_and_relation G G' x X ρ hX M c hG',
    fun hR hx hg X' ρ' hX' => laurent_series_solution_equivalence.solution_equivalence_main cells hR hG hX hX' hx hg⟩⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
