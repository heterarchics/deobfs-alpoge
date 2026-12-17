import Proofs.additive_error_approximation
import Proofs.uniform_growth_bound
import Proofs.axiom_hierarchy
import Proofs.exact_height_shift

namespace bounded_height_framework.smooth_proper_integral_curve

theorem exact_height_shift_field_extension_valuation_3 : exact_height_shift_field_extension_valuation_2 := filter_structure_shift_lift_convexity.condition_level_9_implies_exact_height_shift filter_structure_shift_lift_convexity.condition_level_9_with_descend_holds

theorem uniform_bound_property_field_extension_valuation_3 : uniform_bound_property_field_extension_valuation_2 := uniform_bound_from_additive_error_and_height_shift additive_error_bound_main exact_height_shift_field_extension_valuation_3

theorem is_glb_pair_bound (F : Type) [Field F] [NumberField F] (P : Pair F) (hyp : 2 < 2 * P.C.genus_2 + P.frame_degree) :
    IsGLB {h | P.pair_height_property h} (minimal_bound_def F P) := by
  obtain ⟨N, Φ, hΦ⟩ := is_adic_complete_span_p _ _ hyp
  obtain ⟨i, w, hw⟩ := hΦ F P rfl rfl
  obtain ⟨c, hc⟩ := additive_error_bound_main _ _ hyp (Φ i).togeometric_setup_structure _ _ _ _ _ (Φ i).composition_is_well_behaved (Φ i).pos (Φ i).presentation
  obtain ⟨c', hc'⟩ := exact_height_shift_field_extension_valuation_3 _ _ hyp (Φ i).togeometric_setup_structure _ _ _ _ _ (Φ i).composition_is_well_behaved (Φ i).pos (Φ i).presentation
  exact isGLB_csInf ⟨_, hc' F P w rfl hw⟩ ⟨w - c, fun h hh => sub_le_iff_le_add.2 (hc F P w rfl hw h hh)⟩

end bounded_height_framework.smooth_proper_integral_curve
