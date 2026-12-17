import Proofs.valuation_ring_integral_closure
import Proofs.hensel_lift_criterion

namespace bounded_height_framework.height_bound_conjectures_2.Field

theorem two_point_galois_norm_condition (m : genus_classification) (n : diophantine_approximation_main.hahn_series_splitting) (o : diophantine_approximation_main.main_statement_prop) : extended_scheme_height_properties := by
  intro F K _ _ _ _ g j pos hK ht
  obtain ⟨cardinality_delta_norm_bounds, ⟨C, hC, hd, e⟩, good⟩ := m F K g j pos hK ht
  refine ⟨⟨e ▸ n F g C pos (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit hC hd, cardinality_delta_norm_bounds⟩, fun w hw h => ?_⟩
  obtain ⟨O, D, μ, Φ, hO, hD, hd', hΦ, e'⟩ := good w h
  exact o F g _ w O D μ Φ pos hO hw hD hd' hΦ e'

end bounded_height_framework.height_bound_conjectures_2.Field
