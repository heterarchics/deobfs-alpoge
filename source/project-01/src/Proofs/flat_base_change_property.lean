module
public import Proofs.ideal_flat_base_transfer

public section

namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer

open bounded_height_framework_2.graded_localization_algebra

theorem flat_base_change_preserves_property_holds : flat_base_change_preserves_property := by
  intro B K ι T L _ _ _ _ _ _ _ y j hj hf hr a c
  have hinj : Function.Injective
      (Algebra.TensorProduct.map j (AlgHom.id B (fin2_decompose B y c))) :=
    Module.Flat.rTensor_preserves_injective_linearMap j.toLinearMap hj
  refine comap_nonZeroDivisors_le_of_injective hinj ?_
  simpa using hr a c

end bounded_height_framework_2.gaussian_theta_transformations.valuation_ring_division_transfer
