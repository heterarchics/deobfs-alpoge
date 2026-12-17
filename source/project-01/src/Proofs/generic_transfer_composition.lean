import Proofs.good_valuation_transfer
import Proofs.alg_dependence_independence_maps

set_option autoImplicit false
namespace ideal_saturation_main_theorems.B
theorem composition_theorem_implication_chain : ambient_hypotheses_bundle_ambient_hypotheses_valuation_transfer → good_point_uniqueness_and_base_change → existence_good_point_prime_generates → generic_transfer_property := by
  intro o gl_integral_lift pb N n d A E J _ _ _ _ _ _ _ G hG
  have : CharZero E := charZero_of_injective_algebraMap (IsFractionRing.injective A E)
  obtain ⟨u, u0, hu⟩ := o.base_change_property N n d 0 0 A E J G hG
  by_cases c : homogeneous_effective_property n d 0 0 (span_2 (algebraMap A E) G) → (saturation_2 (gen (span_2 (algebraMap E (AlgebraicClosure E)) (span_2 (algebraMap A E) G)))).IsPrime
  · exact ⟨u, u0, fun L _ φ p _ g => ⟨hu L φ p g.1, pb N n d E J _ (hu L φ p g.1) (c (hu L φ p g.1))⟩⟩
  obtain ⟨f, alg_closed_val_extension_root⟩ := Classical.not_imp.1 c
  obtain ⟨f1, f2, -⟩ := ((o.gen N E J _).2.2.2 _ (algebraMap E (AlgebraicClosure E))).2.2.2 n d 0 0 f
  obtain ⟨v, v0, ratio_le_sum_cross⟩ := linear_dependence_coefficient_bound.density_zero_filter (linear_dependence_coefficient_bound.nonprime_implies_dependence ((o.gen N _ J _).2.1 (fun _ => d) f1).2.1
    (fun q h => o.radical N _ _ J _ f2 q _ (RingHom.id _) h) alg_closed_val_extension_root)
  refine ⟨v, v0, fun L _ φ p _ g => ?_⟩
  obtain ⟨g1, R, _, _, x, g2, -, eta2_over_eta3_cubed, -⟩ := g
  obtain ⟨⟨R', _, _, j, l⟩, k⟩ := (gl_integral_lift N d L R J _ x g1.1 g2).2.2.2 _ (algebraMap L (AlgebraicClosure L))
  exact (linear_dependence_coefficient_bound.analytic_not (k R' j eta2_over_eta3_cubed l).1.1.2 (ratio_le_sum_cross L φ p)).elim
end ideal_saturation_main_theorems.B
