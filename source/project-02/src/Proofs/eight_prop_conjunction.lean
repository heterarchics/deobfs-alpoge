import Proofs.equivariant_root_sum
noncomputable section
namespace bounded_height_framework.algebraic_independence_bounding
open reduced_basis_valuation frame_valuation_properties

theorem conjunction_of_eight_props_instantiation : nine_prop_implication_chain := by
  intro L dl drop_prefix_x pl fd _ kl pb
  exact ⟨pb,
    fun hc hR => existential_preservation_under_tame pb hc hR,
    fun hc hR => universal_preservation_under_tame dl pb hc hR,
    fun hc hQ hQ' => uniqueness_under_tame fd dl kl pb hc hQ hQ',
    fun hc hQ hφ => product_val_eq_phi L dl drop_prefix_x kl pb hc hQ hφ,
    fun hc hQ hφ => product_valuation_one_at_phi L dl fd kl pb hc hQ hφ,
    fun hc pairwise_sup_bound hQ hφ => product_valuation_n_at_phi L dl fd kl pb hc pairwise_sup_bound hQ hφ,
    fun hc cartan_element_bracket_action hφ => valuation_bound_by_exponent L dl pl fd kl pb hc cartan_element_bracket_action hφ,
    fun hc hX hQ => frame_K_zero_on_Q L dl fd kl pb hc hX hQ,
    fun hc hX level_weight hφ => fiberwise_membership_in_frame_component L dl fd kl pb hc hX level_weight hφ,
    fun hc hX level_weight left_kernel_of_one_minus_eps hφ => fiberwise_span_equals_frame_component L dl fd kl pb hc hX level_weight left_kernel_of_one_minus_eps hφ,
    fun hc tg => fiberwise_dimension_equality L dl fd kl pb hc tg,
    fun hc hφ h0 hψ => equivariant_root_sum_property L dl drop_prefix_x pl fd kl pb hc hφ h0 hψ⟩

end bounded_height_framework.algebraic_independence_bounding
