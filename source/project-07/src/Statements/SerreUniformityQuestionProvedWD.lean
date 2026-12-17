import Statements.SerreUniformityQuestion
import Proofs.fermat161_weierstrass_torsion

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem serre_uniformity_rfl.binary_values_identification : @SerreUniformityQuestion.SerreUniformityRatAbove = @_root_.weierstrass_torsion_reduction_property := rfl

theorem serre_uniformity_rfl.T_r_determine_point : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) = (type_of% @ferat161_weierstrass_torsion_reduction) :=
  congrFun serre_uniformity_rfl.binary_values_identification (2 ^ 2 ^ 161)

theorem serre_uniformity_rfl.sectors_holds : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) := serre_uniformity_rfl.T_r_determine_point.mpr @ferat161_weierstrass_torsion_reduction
