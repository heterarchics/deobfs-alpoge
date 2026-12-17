module
public import Proofs.lattice_quotient_projection

@[expose] public section

namespace valuation_height_bounds_4

theorem weierstrass_lattice_hom_induced_by_scalar (hF : weierstrass_p_surjectivity_and_fiber_structure) {W₁ W₂ : WeierstrassCurve ℂ}
    {L₁ L₂ : PeriodPair} (hL₁ : period_pair_matches_invariants W₁ L₁) (hL₂ : period_pair_matches_invariants W₂ L₂) {a : ℂ}
    (ha : ∀ ω ∈ L₁.lattice, a * ω ∈ L₂.lattice) :
    ∃ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      ∀ z, Ψ (weierstrass_point_map W₁ L₁ z) = weierstrass_point_map W₂ L₂ (a * z) := by
  classical
  have hs := surjective_affine_map hF hL₁
  have key : ∀ z w, weierstrass_point_map W₁ L₁ z = weierstrass_point_map W₁ L₁ w →
      weierstrass_point_map W₂ L₂ (a * z) = weierstrass_point_map W₂ L₂ (a * w) := by
    intro z w h
    have hzw : z - w ∈ L₁.lattice := by
      rw [← kernel_equals_lattice hF hL₁]
      have e := additivity_main_theorem hF hL₁ (z - w) w
      rw [sub_add_cancel, h] at e
      exact add_right_cancel (e.symm.trans (zero_add _).symm)
    have h0 := (kernel_equals_lattice hF hL₂ (a * (z - w))).2 (ha _ hzw)
    have e := additivity_main_theorem hF hL₂ (a * (z - w)) (a * w)
    rwa [← mul_add, sub_add_cancel, h0, zero_add] at e
  have hΨ : ∀ z, weierstrass_point_map W₂ L₂ (a * Function.surjInv hs (weierstrass_point_map W₁ L₁ z)) =
      weierstrass_point_map W₂ L₂ (a * z) := fun z ↦ key _ _ (Function.surjInv_eq hs _)
  refine ⟨{ toFun := fun P ↦ weierstrass_point_map W₂ L₂ (a * Function.surjInv hs P),
            map_zero' := ?_, map_add' := ?_ }, hΨ⟩
  · have e := hΨ 0
    rwa [(kernel_equals_lattice hF hL₁ 0).2 (zero_mem _), mul_zero,
      (kernel_equals_lattice hF hL₂ 0).2 (zero_mem _)] at e
  · intro P Q
    obtain ⟨z, rfl⟩ := hs P
    obtain ⟨w, rfl⟩ := hs Q
    rw [← additivity_main_theorem hF hL₁, hΨ, hΨ, hΨ, mul_add, additivity_main_theorem hF hL₂]

end valuation_height_bounds_4
