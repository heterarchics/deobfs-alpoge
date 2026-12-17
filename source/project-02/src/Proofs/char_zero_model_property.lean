import Proofs.proper_scheme_localization
import Proofs.scheme_morphism_lifting

namespace bounded_height_framework.filter_structure_shift_lift_convexity
open proper_morphism_affine_chart_localization

set_option linter.unusedVariables false in
theorem has_property_implies_char_zero_model_theory (h : has_property_valuation_ring_axioms_9) : graded_localization_algebra := by
  intro F _ _
  refine ⟨fun ι _ ρ hρ => ?_, fun M => ⟨fun U A hU h hA h0 => degree_zero_divisor M hU hA h0, fun F' _ i M' h => ?_⟩⟩
  · obtain ⟨M, U, hU⟩ := model_with_affine_charts ρ hρ
    refine ⟨M, U, hU, fun y => ?_⟩
    obtain ⟨W, hW⟩ := degree_sublattice_existence M y
    exact ⟨W, hW.1, fun j hj hA => hW.mem_3 (hU j hj) hA⟩
  · obtain ⟨π, hπ, e⟩ := exists_map_indexed M i M' h
    exact ⟨π, hπ, fun y => (compatibility_iff_commute M i M' π y).2 e⟩

end bounded_height_framework.filter_structure_shift_lift_convexity
