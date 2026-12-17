module
public import Proofs.submodule_index_structure
public import Proofs.bounded_vector_construction

@[expose] public section
namespace entropy_decomposition_determinant.module_map_teichmuller

def opaque_function_via_compatible_shift_sequences : bounded_poly_property := fun _ _ _ _ _ ζ κ => compatible_shift_sequences ζ κ

end entropy_decomposition_determinant.module_map_teichmuller
