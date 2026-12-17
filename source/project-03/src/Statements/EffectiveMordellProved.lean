import Statements.EffectiveMordellDefinitions
import Proofs.filtration_pair_well_defined
import Proofs.ackermann_finite_classification_bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace effective_mordell

theorem plane_genus_iff : EffectiveMordell.Arithmetic.SmoothCurve.PlaneGenus ↔ _root_.bounded_height_framework.smooth_proper_integral_curve.irreducibility_criterion_prop :=
  forall_congr' fun G => iff_congr Iff.rfl (and_congr Iff.rfl (effective_mordell_plane_curve_equivalence.model G))

theorem T_r_determine_point : EffectiveMordell.Statement ↔
    ((type_of% @_root_.bounded_height_framework.counting_degree_bounds.half_module) ∧ (type_of% @_root_.bounded_height_framework.smooth_proper_integral_curve.plane_genus_iff)) :=
  and_congr (Iff.of_eq effective_mordell_plane_curve_equivalence.definitions_match_reference.2.2.2.2.2.1) plane_genus_iff

theorem t_maps_to_aeval : EffectiveMordell.Statement :=
  T_r_determine_point.mpr ⟨_root_.bounded_height_framework.counting_degree_bounds.half_module, _root_.bounded_height_framework.smooth_proper_integral_curve.plane_genus_iff⟩

theorem row : EffectiveMordell.JointStatement := effective_mordell_plane_curve_equivalence.row t_maps_to_aeval

end effective_mordell

end
