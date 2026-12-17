module
public import Proofs.height_bound_auxiliary

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

theorem piSum_of_families : field_structure_main_convergence := by
  intro main_result_height_bound_roth_theorem_6 transfer sections h_section_41 regular block_decomposition_implies_determinant_inequalities dominance_via_pointwise_bounds lang lang_param count iterated_exponential_bound_lift_preserves_height_bound_2
  refine ⟨fun ⟨h₀, hc, iterated_exp_properties_hold⟩ => ?_, fun ⟨h₀, hc, iterated_exp_properties_hold⟩ => ?_⟩
  · have drop_prefix_x := local_property_base_case iterated_exp_properties_hold
    have ce := h₀.lift_induction_step 0 fun _ h => main_result_height_bound_roth_theorem_6 _ _ h
    have witt_vector_iterated_verschiebung := h₀.lift_induction_step 0 fun _ h =>
      transfer _ _ h (drop_prefix_x.at h₀ 0).boundary_divisor_structure_holds.1 (drop_prefix_x.at h₀ 0).boundary_divisor_structure_holds.2.2.2.2.2.2.1
    have arbitrary_element_extension := h₀.lift_induction_step 1 fun _ h =>
      block_decomposition_implies_determinant_inequalities _ _ h (drop_prefix_x.at h₀ 1).boundary_divisor_structure_holds.1 (ce.at h₀ 1) (witt_vector_iterated_verschiebung.at h₀ 1)
    have algebraic_dependence_scaling_algebraic_dependence_bounds := h₀.lift_induction_step 2 fun _ h =>
      (dominance_via_pointwise_bounds _ _ h (drop_prefix_x.at h₀ 2).boundary_divisor_structure_holds.1 (drop_prefix_x.at h₀ 2).boundary_divisor_structure_holds.2.2.2.2.2.2.2.1 (arbitrary_element_extension.at h₀ 2)).1
        (drop_prefix_x.at h₀ 2).height_upper_bound_holds
    have hs := h₀.lift_induction_step 0 fun _ h => sections _ _ h (drop_prefix_x.at h₀ 0).boundary_divisor_structure_holds.1
      (drop_prefix_x.at h₀ 0).boundary_divisor_structure_holds.2.2.2.2.2.2.2.1 (drop_prefix_x.at h₀ 0).sum_of_heights_height_bounds_special_sets
    have la := h₀.lift_induction_step 3 fun _ h => (lang _ _ h (hs.at h₀ 3)).1 (algebraic_dependence_scaling_algebraic_dependence_bounds.at h₀ 3)
    have interleaved_element_construction := h₀.lift_induction_step 4 fun _ h => lang_param regular _ _ h (la.at h₀ 4)
    have pc := h₀.lift_induction_step 0 fun _ h => count _ _ h
    have lc := h₀.lift_induction_step 5 fun _ h =>
      iterated_exponential_bound_lift_preserves_height_bound_2 _ _ h (pc.at h₀ 5) (la.at h₀ 5) (interleaved_element_construction.at h₀ 5)
    have top : ∀ b, (iterated_99_composition iterated_triple_composition_a)^[99 ^ 0] b ≤ bound_function_1 b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨h_section_41 _ hc, (algebraic_dependence_scaling_algebraic_dependence_bounds.next h₀) _ top, (la.next h₀) _ top, (interleaved_element_construction.next h₀) _ top,
      (lc.next h₀) _ top⟩
  · have drop_prefix_x := local_property_base_case iterated_exp_properties_hold
    have arbitrary_element_extension := h₀.lift_induction_step 0 fun _ h =>
      block_decomposition_implies_determinant_inequalities _ _ h (drop_prefix_x.at h₀ 0).weak.boundary_divisor_structure_holds.1 (drop_prefix_x.at h₀ 0).main_result_height_bound_roth_theorem_6 (drop_prefix_x.at h₀ 0).transfer
    have algebraic_dependence_scaling_algebraic_dependence_bounds := h₀.lift_induction_step 1 fun _ h => (dominance_via_pointwise_bounds _ _ h (drop_prefix_x.at h₀ 1).weak.boundary_divisor_structure_holds.1
      (drop_prefix_x.at h₀ 1).weak.boundary_divisor_structure_holds.2.2.2.2.2.2.2.1 (arbitrary_element_extension.at h₀ 1)).2 (drop_prefix_x.at h₀ 1).height_upper_bound_holds
    have hs := h₀.lift_induction_step 0 fun _ h => sections _ _ h (drop_prefix_x.at h₀ 0).weak.boundary_divisor_structure_holds.1
      (drop_prefix_x.at h₀ 0).weak.boundary_divisor_structure_holds.2.2.2.2.2.2.2.1 (drop_prefix_x.at h₀ 0).weak.sum_of_heights_height_bounds_special_sets
    have la := h₀.lift_induction_step 2 fun _ h => (lang _ _ h (hs.at h₀ 2)).2 (algebraic_dependence_scaling_algebraic_dependence_bounds.at h₀ 2)
    have top : ∀ b, (iterated_99_composition iterated_ackermann_composition)^[99 ^ 0] b ≤ bound_function_2 b := fun b => by
      rw [pow_zero, Function.iterate_one]; exact le_rfl
    exact ⟨h_section_41 _ hc, (algebraic_dependence_scaling_algebraic_dependence_bounds.next h₀) _ top, (la.next h₀) _ top⟩

end bounded_height_framework.height_bound_counting_lift
