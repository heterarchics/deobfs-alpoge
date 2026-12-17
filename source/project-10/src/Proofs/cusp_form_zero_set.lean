module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem cusp_form_zero_set_countable_valuation_height_bounds_5_3 {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ}
    (ha : a 1 ≠ 0) (hf : coeffs_match_qexpansion f a) (σ : SL(2, ℤ)) :
    {z : ℂ | 0 < z.im ∧ ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) (ofComplex z) = 0}.Countable := by
  set g : ℍ → ℂ := (f : ℍ → ℂ) ∣[(2 : ℤ)] σ with g_def
  have hg := (ModularFormClass.holo f).slash 2 (σ : GL (Fin 2) ℝ)
  rw [← ModularForm.SL_slash, ← g_def] at hg
  have hg0 : g ≠ 0 := by
    intro h
    have h_rk_apply : g ∣[(2 : ℤ)] σ⁻¹ = (f : ℍ → ℂ) := by
      rw [g_def, ← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    have rational_in_zmultiples_implies_zero : (f : ℍ → ℂ) = 0 := by
      rw [← h_rk_apply, h, SlashAction.zero_slash]
    have h1 := hf 1
    rw [rational_in_zmultiples_implies_zero, qExpansion_zero, map_zero] at h1
    exact ha (by exact_mod_cast h1.symm)
  have hS : {τ : ℍ | g τ = 0}.Countable := by
    have : DiscreteTopology {τ : ℍ | g τ = 0} := by
      rw [discreteTopology_subtype_iff]
      intro τ _
      refine Filter.inf_principal_eq_bot.mpr ?_
      by_contra kernel_nonzero
      refine hg0 (eq_zero_of_frequently hg (τ := τ) ?_)
      exact kernel_nonzero
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  refine (hS.image ((↑) : ℍ → ℂ)).mono ?_
  rintro z ⟨hz, norm_nonneg_z⟩
  exact ⟨ofComplex z, norm_nonneg_z, by rw [ofComplex_apply_of_im_pos hz]⟩

end valuation_height_bounds_4
