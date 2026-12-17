module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem sl2z_action_invariance_valuation_height_bounds_5_2 : sl2z_action_invariance_valuation_height_bounds_5_3 := by
  intro g γ s hs
  have hinj : Set.InjOn (fun z ↦ ↑((γ : GL (Fin 2) ℝ) • ofComplex z) : ℂ → ℂ) (UpperHalfPlane.coe '' s) :=
    .image_of_comp <| by simp
  have main := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (Set.forall_mem_image.mpr fun z _ ↦
      (hasStrictFDerivAt_smul (γ : GL (Fin 2) ℝ) z).hasFDerivAt.hasFDerivWithinAt) hinj
    (fun w ↦ ‖g (ofComplex w)‖ₑ ^ 2)
  have h_zero_locus_prop : UpperHalfPlane.coe '' ((fun τ ↦ γ • τ) '' s) =
      (fun z ↦ ↑((γ : GL (Fin 2) ℝ) • ofComplex z) : ℂ → ℂ) '' (UpperHalfPlane.coe '' s) := by
    simp [Set.image_image, ModularGroup.sl_moeb]
  unfold squared_norm_integral
  rw [h_zero_locus_prop, main]
  apply setLIntegral_congr_fun hs
  rintro _ ⟨τ, -, rfl⟩
  simp [ModularForm.SL_slash_apply, det_smulFDeriv]
  rw [mul_pow, ← ENNReal.inv_pow, ← pow_mul, mul_comm]

end valuation_height_bounds_4
