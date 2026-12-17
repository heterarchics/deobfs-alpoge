import Proofs.hensel_dvr_implications
import Proofs.curve_point_valuation
import Proofs.poly_approx_decomposition
import Proofs.mv_poly_poly_iso
import Proofs.splitting_character_existence

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
open integral_covering_and_lifting integral_covering_and_lifting.coefficient_bundle curve_point_valuation_bounds smooth_approximation_tools_2.hahn_series_splitting

theorem main_result_164 : pair_with_step_bound_implies_smoothness_of_discriminant := by
  intro hC R _ _ _ g D hg hs hD hdisc
  have hcop : (4 * g + 1).Coprime (4 * g) := by
    rw [Nat.coprime_comm, Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  have hrel : ∀ (t : Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) (u : Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)),
      ∃ F, bivariate_vanishing_with_weighted_degree_bound (4 * g + 1) (4 * g) (curve_point_with_extra D t) (curve_point D u) F := fun t u =>
    (hC.height_with_iff.relation R (4 * g + 1) (4 * g) _ _ (by omega) (by omega) hcop (poly_4g1_has_valuation_bound hD t)
      (poly_4g_has_valuation_bound hD u)).2.2.2 g D inferInstance hD (poly_of_4g1_indices_in_ring t) (poly_of_4g_indices_in_ring u)
  choose F hF using hrel
  have h_deformation := splitting_character_existence.span_range_f_is_top hC hD hg hs hdisc F hF
  rw [← RingHom.smooth_algebraMap]
  refine RingHom.Smooth.ofLocalizationSpanTarget _ _ h_deformation ?_
  rintro ⟨_, ⟨l, rfl⟩⟩
  have aeval_homogeneous_scaling_span_integrality_transcendence := tale_chart_data.smooth_localization_away_derivative hC.height_with_iff (by omega) (by omega) hcop (poly_of_4g1_indices_in_ring l.1) (poly_of_4g_indices_in_ring l.2)
    (poly_4g1_has_valuation_bound hD l.1) (poly_4g_has_valuation_bound hD l.2) (hF l.1 l.2) fun x hx =>
      hahn_series_approximation_decomposition.pderiv_aeval_in_adjoin hC.height_with_iff hD (by omega) (by omega) hcop (poly_of_4g1_indices_in_ring l.1) (poly_of_4g_indices_in_ring l.2)
        (poly_4g1_has_valuation_bound hD l.1) (poly_4g_has_valuation_bound hD l.2) (hF l.1 l.2) hx
  rw [← IsScalarTower.algebraMap_eq, RingHom.smooth_algebraMap]
  exact aeval_homogeneous_scaling_span_integrality_transcendence

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
