import Proofs.property_transference_main

noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions

theorem universal_implication_yields_smoothness (h : ∀ T : problem_data, T.problem_valid → G_property_transference_main_9 T) : existence_of_smoothness_bounded_height_framework_3 := by
  intro T hT
  by_contra kernel_nonzero
  have key : ∀ i : ℕ, ∃ (J : ℝ) (y : T.V → T.ι → ℤ) (M : ℤ),
      ((i : ℕ) : ℝ) ≤ J ∧ T.Val i J y ∧ M ≠ 0 ∧ one_le_pow_2 M ≤ T.k * J ∧ ¬ G_property_transference_main_8 T J y M := by
    intro i
    have hi : ¬ T.admissible_tree_pullback_submodule i i := fun hh => kernel_nonzero ⟨i, i, hh⟩
    simp only [problem_data.admissible_tree_pullback_submodule, not_forall, exists_prop] at hi
    obtain ⟨J, left_kernel_of_one_minus_eps, y, hy, M, hM, ring_equiv_mul_div_identity, hc⟩ := hi
    exact ⟨J, y, M, left_kernel_of_one_minus_eps, hy, hM, ring_equiv_mul_div_identity, hc⟩
  choose J y M left_kernel_of_one_minus_eps using key
  obtain ⟨i, hi⟩ := h T hT J y M fun i => ⟨(left_kernel_of_one_minus_eps i).1, (left_kernel_of_one_minus_eps i).2.1, (left_kernel_of_one_minus_eps i).2.2.1, (left_kernel_of_one_minus_eps i).2.2.2.1⟩
  exact (left_kernel_of_one_minus_eps i).2.2.2.2 hi

theorem five_hypotheses_imply_smoothness_existence (hD : G_property_transference_main_2 module_map_teichmuller.opaque_function_via_compatible_shift_sequences) (hL : G_property_transference_main_3 module_map_teichmuller.opaque_function_via_compatible_shift_sequences) (hA : G_property_transference_main_6 module_map_teichmuller.opaque_function_via_compatible_shift_sequences)
    (hR : sieve_main_bounds module_map_teichmuller.opaque_function_via_compatible_shift_sequences) (hB : bad_point_implication_chain module_map_teichmuller.opaque_function_via_compatible_shift_sequences) : existence_of_smoothness_bounded_height_framework_3 :=
  universal_implication_yields_smoothness (hB hL (hA hD) hR)

theorem positivity_and_five_hypotheses_imply_smoothness_existence (hP : ∀ R : ultrafilter_growth_data, 0 < R.n → Nonempty (module_map_teichmuller.exact_normal_structure module_map_teichmuller.opaque_function_via_compatible_shift_sequences R))
    (hD : G_property_transference_main_2 module_map_teichmuller.opaque_function_via_compatible_shift_sequences) (hW : G_property_transference_main_4 module_map_teichmuller.opaque_function_via_compatible_shift_sequences) (hA : G_property_transference_main_6 module_map_teichmuller.opaque_function_via_compatible_shift_sequences)
    (hR : sieve_main_bounds module_map_teichmuller.opaque_function_via_compatible_shift_sequences) (hB : bad_point_implication_chain module_map_teichmuller.opaque_function_via_compatible_shift_sequences) : existence_of_smoothness_bounded_height_framework_3 :=
  five_hypotheses_imply_smoothness_existence hD (hW hP) hA hR hB

end bounded_height_framework.G
