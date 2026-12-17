import Proofs.diophantine_axiom_framework
import Proofs.complexify_derivation_lift

set_option autoImplicit false

open TensorProduct

namespace ideal_saturation_main_theorems

theorem implies_opaque : derivation_frame_existence.local_extension_map → analytic_extension_property_ideal_saturation_main_theorems := by
  intro hF p k A _ _ _ _ _ δ φ v
  obtain ⟨t, ht⟩ := inverse_sq_list.coeff_invert_map k A
  obtain ⟨c, B, hB, h⟩ := hF ℂ (ℂ ⊗[k] A) t (fun z => (z : ℂ ⊗[k] A)) (∑ i, v i • inverse_sq_list.span_2 (δ i))
    (by convert ht using 2; ext z; simp)
  set R : ℝ := 1 + ∑ i : t, ‖inverse_sq_list.scaled_y0 φ (i : ℂ ⊗[k] A)‖ with r_def
  have hs0 : 0 ≤ ∑ i : t, ‖inverse_sq_list.scaled_y0 φ (i : ℂ ⊗[k] A)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hR : 1 ≤ R := le_add_of_nonneg_right hs0
  have hy : ∀ i : t, ‖inverse_sq_list.scaled_y0 φ (i : ℂ ⊗[k] A)‖ ≤ R := fun i =>
    le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (f := fun j : t => ‖inverse_sq_list.scaled_y0 φ (j : ℂ ⊗[k] A)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i))
  obtain ⟨Φ', h0, hs⟩ := h (inverse_sq_list.scaled_y0 φ) R hR hy
  have hr : 0 < (B * R ^ c)⁻¹ := inv_pos.mpr (mul_pos hB (pow_pos (by linarith) c))
  refine ⟨(B * R ^ c)⁻¹, fun y => ((Φ' (y 0)).restrictScalars k).comp Algebra.TensorProduct.includeRight,
    hr, ?_, ?_⟩
  · ext x
    simp [h0, inverse_sq_list.lift_algebra_hom_tmul_eval]
  · intro x
    have hg : ∀ s ∈ Metric.ball (0 : ℂ) (B * R ^ c)⁻¹,
        HasDerivAt (fun t => Φ' t (1 ⊗ₜ x)) (Φ' s ((∑ i, v i • inverse_sq_list.span_2 (δ i)) (1 ⊗ₜ x))) s :=
      fun s hs' => (hs s hs').1 _
    obtain ⟨ha, hd⟩ := inverse_sq_list.field_sum_sq_bound hg hr
    refine ⟨ha, hd.trans ?_⟩
    rw [h0]
    exact inverse_sq_list.lift_sum_derivations_eval δ v φ x

end ideal_saturation_main_theorems
