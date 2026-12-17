import Proofs.valuation_norm_properties
import Proofs.norm_decomposition_properties

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem base_props_imply_nonzero_valuation_result : base_and_props_implies_prop_g := by
  intro hB hS hE L Ω K _ _ _ _ _ t x ht hx Y _ _ Λ ν U hI hpos
  obtain ⟨hA, hIn⟩ := hI
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht Y Y Y
  have hr : finrank Ω U ≠ 0 := by
    intro h0
    have frame_derivative_formula : ∀ b : ring_hom_data L t, atom_2 Ω (ν b) (lift_to_extended_index U) = 1 := by
      intro b
      have : IsEmpty (Fin (finrank Ω U)) := by rw [h0]; infer_instance
      simp [atom_2]
    have h1 : volume_of_submodule ν U = 0 := by
      simp only [volume_of_submodule, frame_derivative_formula, valuation_one_eq_zero_reduced_basis_valuation]
      exact hM.integral_axioms_2.zero_2
    linarith
  have kernel_nonzero : U ≠ ⊥ := by
    rintro rfl
    exact hr (finrank_bot Ω Y)
  have finrank_pos_7 : (0 : ℝ) < finrank Ω U := by exact_mod_cast Nat.pos_of_ne_zero hr
  have hq : 0 < volume_of_submodule ν U / finrank Ω U := div_pos hpos finrank_pos_7
  obtain ⟨v, hvU, cons_le_sum_pairs, h_val_lt_one_12⟩ := hD.small ν U (volume_of_submodule ν U / finrank Ω U / 2) hA kernel_nonzero (by linarith)
  obtain ⟨h_contour_integral_eq, -⟩ := hD.line ν U v hA hvU cons_le_sum_pairs
  obtain ⟨a, ha0, hab⟩ :=
    hS L Ω t ht (fun b => neg_log (ν b v)) h_contour_integral_eq (by unfold norm_of_vector at h_val_lt_one_12; linarith)
  refine ⟨a • v, smul_ne_zero ha0 cons_le_sum_pairs, fun V hV => ?_⟩
  obtain ⟨b, hb⟩ := hE L Ω t ht (V.comap (algebraMap Ω K)) (fun c => hV c)
  refine hIn b V (fun c hc => hb c hc) (a • v) (U.smul_mem a hvU) ?_
  rw [nu_is_homogeneous (hA.1 b) a hvU]
  have key : 0 ≤ neg_log (b.1 a) + neg_log (ν b v) := hab b
  by_cases h0 : ν b v = 0
  · simp [h0]
  have ha' : b.1 a ≠ 0 := (Valuation.ne_zero_iff _).2 ha0
  rw [← log_mul_nonneg ha' h0] at key
  rw [← not_lt]
  intro hlt
  have : 0 < Real.log ((b.1 a * ν b v : ℝ≥0) : ℝ) := Real.log_pos (by exact_mod_cast hlt)
  simp only [neg_log] at key
  linarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure
