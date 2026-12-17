import Proofs.separable_discriminant_topology
import Proofs.fiber_bijection_polynomial_divisibility

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

theorem box_twist_implies_analytic_characterization : conclusion_d := by
  intro hL hF B γ k d φ f u hB hk hφ hf he hN
  obtain ⟨b, x, H⟩ := exists_interpolation_data hF hB hk hφ hf he
  obtain ⟨Δ, hΔ, hloc⟩ := separable_cofinite_discriminant_nonzero H.cofinite
  obtain ⟨hS, total_coeff_degree⟩ := hloc.domain_properties_degree_k hΔ hk H.natDegree
  refine ⟨Δ, x, hS, total_coeff_degree, H.point, fun y hy => H.maps_to_zero hy, fun h => ⟨?_, H.fiber_function_constant hL.weakly_differentiable_of_norm_bounded hS hloc hN⟩⟩
  rintro ⟨y, hy⟩
  obtain ⟨infimum_related_value, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := H.integral_lift_vanishing Δ y
  refine ⟨(hL.weakly_differentiable_of_norm_bounded 1 _ _ hS).2.2.1 _ _ infimum_related_value fun z hz => (hy z hz).symm, fun β => ?_⟩
  obtain ⟨r, hr, M, hM⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure β
  exact ⟨r, hr, M, fun z hz => (hy z ⟨mem_univ _, hz.2⟩).symm ▸ hM z hz⟩

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
