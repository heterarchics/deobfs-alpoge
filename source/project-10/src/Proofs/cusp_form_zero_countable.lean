module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem cusp_form_zero_set_countable_valuation_height_bounds_5_2 {M : ℕ} (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ)
    (hf : coeffs_match_qexpansion f a) (ha : a 1 ≠ 0) : {τ : ℍ | f τ = 0}.Countable := by
  set F : ℂ → ℂ := (f : ℍ → ℂ) ∘ ofComplex
  have pow_ne_zero_2 : ∀ τ : ℍ, F τ = f τ := fun τ ↦ by simp [F, ofComplex_apply]
  have hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.im} :=
    (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)).analyticOnNhd
      isOpen_upperHalfPlaneSet
  rcases hF.eqOn_zero_or_eventually_ne_zero_of_preconnected
      (convex_halfSpace_im_gt 0).isPreconnected with h0 | kernel_nonzero
  ·
    have rational_in_zmultiples_implies_zero : (f : ℍ → ℂ) = 0 := by
      funext τ
      rw [← pow_ne_zero_2]
      exact h0 τ.im_pos
    have h1 := hf 1
    rw [rational_in_zmultiples_implies_zero, qExpansion_zero] at h1
    exact absurd (by simpa using h1.symm : (a 1 : ℂ) = 0) (by exact_mod_cast ha)
  ·
    have hdisc : IsDiscrete ({z : ℂ | F z = 0} ∩ {z : ℂ | 0 < z.im}) :=
      isDiscrete_of_codiscreteWithin kernel_nonzero
    have h_factorization_4 := (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hdisc
    refine (h_factorization_4.preimage UpperHalfPlane.coe_injective).mono fun τ hτ ↦ ?_
    exact ⟨by simpa [pow_ne_zero_2] using hτ, τ.im_pos⟩

end valuation_height_bounds_4
