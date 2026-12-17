import Proofs.valuation_reduction_props_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure

open Module reduced_basis_valuation IntermediateField binary_tree ultraproduct_transfer_framework Filter special_subvariety_dynamical_conjectures Val
open scoped Classical NNReal

theorem final_result_implies_prop_h : prop_h_cone_bound_implication_chain := by
  intro cl or k K _ _ _ _ X s b hb w φ hφ
  obtain ⟨-, -, -, -, ho⟩ := or k K X s b hb
  rw [mem_ring_iff_sum_decomposition cl] at hφ
  refine ⟨fun w' ψ hψ => ?_, fun ψ hψ => ?_, fun y hy => ?_, fun y hy hc => ?_⟩
  · rw [mem_ring_iff_sum_decomposition cl] at hψ ⊢
    intro y
    convert y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (hφ y) (hψ y) using 1
    push_cast
    ring
  · rw [mem_ring_iff_sum_decomposition cl] at hψ ⊢
    intro y
    obtain ⟨h1, h2⟩ := X.frame_derivative_and_K_identity cl.trivial_on_base cl.exists_derivation_unit cl.derivation_scaling_value cl.frame_k_formula y (y.valuation_uniformizer_val cl.h_val_surjective)
    generalize X.D y.frame_K_of_other_place = θ at h1 h2
    have h3 : y.upper_tail_sup (X.K y) θ⁻¹ := .inr (by rw [y.valuation_inv_negates cl.valuation_log_index_multiplicative_height_valuation_decompositio h1, h2])
    have h4 : y.upper_tail_sup (-X.K y) θ := .inr (by rw [h2, neg_neg])
    have h5 (a) (h : y.upper_tail_sup (-(w * X.K y)) a) : ∃ f, y.upper_tail_sup 0 f ∧ a = f * θ ^ w :=
      ⟨a * θ⁻¹ ^ w, by simpa using y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio h (val_power_mul cl h3 w), by simp [h1]⟩
    obtain ⟨f, hf, rfl⟩ := h5 φ (hφ y)
    obtain ⟨f', hf', rfl⟩ := h5 ψ (hψ y)
    have e : f * θ ^ w * X.D (f' * θ ^ w) - f' * θ ^ w * X.D (f * θ ^ w) = θ ^ (2 * w) * (f * X.D f' - f' * X.D f) := by
      simp only [X.D.leibniz, smul_eq_mul]
      ring
    rw [e]
    convert y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (val_power_mul cl h4 (2 * w)) (y.val_sub_valuation_algebraic_properties_3 cl.valuation_log_index_multiplicative_height_valuation_decompositio cl.multiplicative_to_additive_valuation
      (y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio hf (val_neg_degree_bound cl X hf')) (y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio hf' (val_neg_degree_bound cl X hf))) using 1
    push_cast
    ring
  · obtain ⟨-, -, h1, h2, -⟩ := (ho y).2 _ (cl.val_residue_approx k K y _ hy)
    have h3 : y.upper_tail_sup (X.K y) (minimal_poly_product X b) := by
      by_cases hc : y.val X.x ∈ Set.range b
      · obtain ⟨i, hi⟩ := hc
        rw [minimal_poly_product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← add_zero (X.K y)]
        exact y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (.inr (by rw [h1, hi]; omega))
          (compatibility_condition_extension_data_boundedness.finprod_2 cl _ fun j _ => compatibility_condition_extension_data_boundedness.sub_2 cl ⟨hy, rfl⟩ (.const cl (b j))).1
      · rw [h2 hc]
        exact (compatibility_condition_extension_data_boundedness.minimal_poly_product cl ⟨hy, rfl⟩ b).1
    simpa using y.field_valuation_mul cl.valuation_log_index_multiplicative_height_valuation_decompositio (hφ y) (val_power_mul cl h3 w)
  · have h1 := ((ho y).2 _ (cl.val_residue_approx k K y _ hy)).2.2.2.1 hc
    have h2 : y.upper_tail_sup 0 φ := by simpa [h1] using hφ y
    exact ⟨h2, by simpa [h1] using val_neg_degree_bound cl X h2⟩

end bounded_height_framework.scheme_height_bounds.matrix_step_function_data_structure
