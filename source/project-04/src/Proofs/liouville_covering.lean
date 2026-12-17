import Proofs.slice_discriminant_transfer

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

open slice_discriminant_transfer in
theorem liouville_covering_implication_theorem : liouville_and_covering_implies_slice_properties := fun root_in_subfield sh _ _ _ _ hU =>
  ⟨slice_discriminant_nonzero_ae root_in_subfield hU, fun _ ha => ⟨slice_property_from_discriminant sh hU ha, slice_invariant_from_discriminant sh hU ha, fun _ => slice_preserves_property_slice_discriminant_transfer_2 sh hU ha,
    fun _ => slice_preserves_property_slice_discriminant_transfer_3 sh hU ha, fun _ => slice_preserves_bound sh hU ha, slice_alpha_le_U_alpha, U_alpha_le_slice_alpha⟩⟩

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
