import Proofs.cocycle_group_law
import Proofs.bundle_context_extension
namespace bounded_height_framework.algebraic_independence_bounding

theorem theorem_yielding_defining_structure : theorem_yielding_defining_structure_2 := fun hD hT h_divides _ hP hR =>
  { el := fun hC cubic_expansion_param hy => graph_labels_and_bundle_constructions.bounded_family_from_pointwise hD hT hP hR hC cubic_expansion_param hy
    eq := fun hC hφ hψ => graph_labels_and_bundle_constructions.bounded_families_coincide hD hT hP hR hC hφ hψ
    const := fun hC ha => graph_labels_and_bundle_constructions.algebra_map_is_bounded hD hT hP hR hC ha
    gen := fun j hC => graph_labels_and_bundle_constructions.z_projection_is_bounded hD hT hP hR hC j
    add := fun hC hφ hψ => graph_labels_and_bundle_constructions.cocycle_add hD hT h_divides hP hR hC hφ hψ
    mul := fun hC hφ hψ => graph_labels_and_bundle_constructions.cocycle_mul hD hT h_divides hP hR hC hφ hψ
    inv := fun hC hφ => graph_labels_and_bundle_constructions.cocycle_inv hD hT h_divides hP hR hC hφ
    graph := fun hC cartan_element_bracket_action he h => graph_labels_and_bundle_constructions.universal_property_of_solution hD hT hP hR hC cartan_element_bracket_action he h
    ex := fun e hC cartan_element_bracket_action hb h => graph_labels_and_bundle_constructions.existence_of_bounded_witness hD hT hP hR hC e cartan_element_bracket_action hb h }

end bounded_height_framework.algebraic_independence_bounding

