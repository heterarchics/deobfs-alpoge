module
public import Proofs.height_bound_auxiliary
public import Proofs.pair_decomposition_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift

theorem main_theorem_3 : existence_of_type_and_map := fun P m k N f hf =>
  existence_of_type_and_map.pair_decomposition_existence P m k N f hf

end bounded_height_framework.height_bound_counting_lift
