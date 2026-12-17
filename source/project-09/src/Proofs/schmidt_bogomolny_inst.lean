import Proofs.schmidt_bogomolny_height
import Proofs.height_bound_scaling

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift

theorem term_dbzxrw : jacobi_extension_height := fun _ _ _ _ _ =>
  ⟨jacobi_extension_height.multiply_index_preserves_property_one, jacobi_extension_height.multiply_index_preserves_property_zero⟩

end bounded_height_framework.height_bound_counting_lift
