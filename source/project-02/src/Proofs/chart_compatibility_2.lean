import Proofs.jacobian_chart_compatibility
import Proofs.power_series_basis_span
import Proofs.hahn_series_base_change_3
import Proofs.twisted_laurent_series

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

theorem chart_compatibility_implies_opaque_conclusion : jacobian_chart_implies_chart_ring_properties := by
  intro orbit_separation R _ g C hC
  refine ⟨power_series_basis_span.ring_iff_finite_sum_expansion hC, fun j hj => power_series_basis_span.f_k_weierstrass hC hj,
    fun C' hC' hg hr => power_series_basis_span.canonical_structure_unique hC hC' hg hr, power_series_basis_span.ring_is_adjoin_finite_set hC,
    fun μ => ?_, fun R' _ ρ => ⟨BaseChange.map_preserves_surjectivity ρ hC, BaseChange.wronskian_ring_hom_compat ρ C, BaseChange.differential_operator_property_preserved ρ,
      fun y hy => BaseChange.map_ring_membership ρ hy, fun C' μ Φ Φ' _ h diagonalize_cover_result hcomm => BaseChange.equivalence_base_change ρ h diagonalize_cover_result hcomm⟩,
    fun R₀ _ ρ hρ hc => BaseChange.curve_base_change_existence ρ hρ hC (power_series_basis_span.ring_iff_finite_sum_expansion hC) hc⟩
  obtain ⟨Φ, hΦ, co_intertwining⟩ := ((orbit_separation R).2 μ).1
  obtain ⟨C', h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ := laurent_series_twist.witt_vector_ev_factorization hC hΦ co_intertwining
  exact ⟨C', Φ, h1, h2, h3, co_intertwining, h4, h5, reduction_coordinate_height_dichotomy⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
