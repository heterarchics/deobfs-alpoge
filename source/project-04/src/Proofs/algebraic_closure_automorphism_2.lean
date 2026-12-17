module
public import Proofs.alg_closed_ring_hom_surj
public import Proofs.alg_closed_field_iso

@[expose] public section

namespace valuation_height_bounds_4

private theorem algebraic_closure_maps_to_algebraic_complex {F : Type} [Field F] [NumberField F]
    (ι : AlgebraicClosure F →+* ℂ) (x : AlgebraicClosure F) : IsAlgebraic ℚ (ι x) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom ι.toRatAlgHom

private theorem automorphism_lifts_through_embedding {F : Type} [Field F] [NumberField F]
    (ι : AlgebraicClosure F →+* ℂ) (φ : ℂ →+* ℂ) (x : AlgebraicClosure F) :
    ∃ y, ι y = φ (ι x) :=
  RingHom.mem_range.mp
    (alg_closed_ring_hom_surjective_on_algebraic ι ((algebraic_closure_maps_to_algebraic_complex ι x).algHom φ.toRatAlgHom))

theorem extend_automorphism_to_algebraic_closure {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (hι : ι.comp (algebraMap F _) = σ) (τ : ℂ ≃+* ℂ)
    (hτ : (τ : ℂ →+* ℂ).comp σ = σ) :
    ∃ g : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, ∀ x, ι (g x) = τ (ι x) := by
  choose f hf using automorphism_lifts_through_embedding ι (τ : ℂ →+* ℂ)
  choose f' hf' using automorphism_lifts_through_embedding ι (τ.symm : ℂ →+* ℂ)
  have hinj := ι.injective
  let g : AlgebraicClosure F ≃+* AlgebraicClosure F :=
    { toFun := f
      invFun := f'
      left_inv := fun x => hinj (by rw [hf', hf]; simp)
      right_inv := fun x => hinj (by rw [hf, hf']; simp)
      map_mul' := fun x y => hinj (by simp [hf])
      map_add' := fun x y => hinj (by simp [hf]) }
  refine ⟨AlgEquiv.ofRingEquiv (f := g) fun a => hinj ?_, fun x => hf x⟩
  have h1 := RingHom.congr_fun hι a
  have h2 := RingHom.congr_fun hτ a
  simp only [RingHom.comp_apply] at h1 h2
  change ι (f _) = _
  rw [hf, h1]
  exact h2

end valuation_height_bounds_4
