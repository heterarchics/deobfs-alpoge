import Statements.EffectiveMordellSharp
import Proofs.filtration_pair_well_defined

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace effective_mordell_reference

theorem absolute_log_height_ref_eq : @EffectiveMordellSharp.AbcStatement.absoluteLogHeight = @_root_.diophantine_approximation_height_bounds.ht := rfl
theorem smooth_D_eq : @EffectiveMordellSharp.Arithmetic.D.Smooth = @_root_.bounded_height_framework.D.bezout_condition := rfl
theorem superelliptic_condition_eq : @EffectiveMordellSharp.Arithmetic.D.SuperellipticCondition = @_root_.bounded_height_framework.D.degree_relation_condition := rfl
theorem hP_eq : @EffectiveMordellSharp.Arithmetic.D.hP = @_root_.bounded_height_framework.D.height_of_mv_polynomial := rfl
theorem hU_eq : @EffectiveMordellSharp.Arithmetic.D.hU = @_root_.bounded_height_framework.D.height_of_univariate_polynomial := rfl
theorem superelliptic_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.Superelliptic = @_root_.bounded_height_framework.counting_degree_bounds.height_bound_squarefree_roots := rfl
theorem smooth_plane_eq : @EffectiveMordellSharp.Arithmetic.CurveHeights.SmoothPlane = @_root_.bounded_height_framework.counting_degree_bounds.height_bound_multivariate_ratio_statement := rfl

theorem T_r_determine_point : EffectiveMordellSharp.Special = (_root_.bounded_height_framework.counting_degree_bounds.height_bound_multivariate_ratio_statement ∧ _root_.bounded_height_framework.counting_degree_bounds.height_bound_squarefree_roots) := rfl

theorem t_maps_to_aeval : EffectiveMordellSharp.Special := Eq.mpr T_r_determine_point (⟨_root_.bounded_height_framework.counting_degree_bounds.height_bound_multivariate_ratio_diophantine_height_bounds_6, _root_.bounded_height_framework.counting_degree_bounds.uniform_power_point_bound_exists_diophantine_height_bounds_6⟩ : _root_.bounded_height_framework.counting_degree_bounds.height_bound_multivariate_ratio_statement ∧ _root_.bounded_height_framework.counting_degree_bounds.height_bound_squarefree_roots)

end effective_mordell_reference
