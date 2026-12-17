import Proofs.main_approximation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val IntermediateField
open scoped NNReal Classical

namespace galois_invariance_main

variable {F K : Type} [Field F] [Algebra F dual_algebraic_closure_Q] [Field K] [Algebra dual_algebraic_closure_Q K] {n : ℕ} (C : integral_data F K n)

theorem phi_aeval_comp (γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) (x : K) (hx : C.ρ γ x = x) (p : dual_algebraic_closure_Q[X]) :
    C.ρ γ (aeval x p) = aeval x (p.map (γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q)) := by
  have h1 : ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap dual_algebraic_closure_Q K) =
      (algebraMap dual_algebraic_closure_Q K).comp (γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q) := RingHom.ext fun c => C.aeval_intertwining γ c
  calc C.ρ γ (aeval x p) = ((C.ρ γ : K ≃+* K) : K →+* K) (p.eval₂ (algebraMap dual_algebraic_closure_Q K) x) := by
        rw [aeval_def]; rfl
    _ = p.eval₂ (((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap dual_algebraic_closure_Q K)) (C.ρ γ x) := Polynomial.hom_eval₂ _ _ _ _
    _ = aeval x (p.map (γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q)) := by rw [h1, hx, aeval_def, Polynomial.eval₂_map]

theorem finset_membership_weight (x : K) (τ : K ≃+* K) (h1 : τ x = x)
    (h2 : ∀ c, ∃ c', τ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K c') : ∀ a ∈ dual_algebraic_closure_Q⟮x⟯, τ a ∈ dual_algebraic_closure_Q⟮x⟯ := by
  intro a ha
  let S' : IntermediateField dual_algebraic_closure_Q K := ((dual_algebraic_closure_Q⟮x⟯).toSubfield.comap (τ : K →+* K)).toIntermediateField
    (fun c => by
      obtain ⟨c', hc'⟩ := h2 c
      show τ (algebraMap dual_algebraic_closure_Q K c) ∈ dual_algebraic_closure_Q⟮x⟯
      rw [hc']
      exact (dual_algebraic_closure_Q⟮x⟯).algebraMap_mem c')
  have hle : dual_algebraic_closure_Q⟮x⟯ ≤ S' := adjoin_simple_le_iff.2 (show τ x ∈ dual_algebraic_closure_Q⟮x⟯ by
    rw [h1]; exact mem_adjoin_simple_self dual_algebraic_closure_Q x)
  exact hle ha

end galois_invariance_main

theorem galois_invariance_main_result : galois_invariance_main := by
  intro V F K _ _ _ _ _ _ n C X s N b hP
  have hγ : ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, ∀ a : F, γ (up a) = up a := fun γ a => γ.commutes a
  refine ⟨fun γ _ => ?_, fun φ hφ ht γ => ?_⟩
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hs := hP.points.upper_range_set_is_closed γ
    choose τ hτ using hs
    have hinj : Function.Injective τ := fun i j h => hP.points.inj (γ.injective (by rw [hτ, hτ, h]))
    unfold minimal_poly_product
    rw [map_prod]
    simp only [map_sub, C.aeval_intertwining, hx]
    exact Fintype.prod_bijective τ (Finite.injective_iff_bijective.1 hinj) _ _ (fun i => by rw [hτ])
  · have hx : C.ρ γ X.x = X.x := hP.rat γ (hγ γ)
    have hxs : (C.ρ γ).symm X.x = X.x := (C.ρ γ).symm_apply_eq.2 hx.symm
    have hcs : ∀ c, (C.ρ γ).symm (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (γ.symm c) := fun c =>
      (C.ρ γ).symm_apply_eq.2 (by rw [C.aeval_intertwining, γ.apply_symm_apply])
    have hA := galois_invariance_main.finset_membership_weight X.x (C.ρ γ) hx (fun c => ⟨γ c, C.aeval_intertwining γ c⟩)
    have hA' := galois_invariance_main.finset_membership_weight X.x (C.ρ γ).symm hxs (fun c => ⟨γ.symm c, hcs c⟩)
    let e₁ : dual_algebraic_closure_Q⟮X.x⟯ ≃+* dual_algebraic_closure_Q⟮X.x⟯ :=
      { toFun := fun a => ⟨C.ρ γ a, hA a.1 a.2⟩
        invFun := fun a => ⟨(C.ρ γ).symm a, hA' a.1 a.2⟩
        left_inv := fun a => Subtype.ext ((C.ρ γ).symm_apply_apply a.1)
        right_inv := fun a => Subtype.ext ((C.ρ γ).apply_symm_apply a.1)
        map_mul' := fun a b => Subtype.ext (map_mul (C.ρ γ) a.1 b.1)
        map_add' := fun a b => Subtype.ext (map_add (C.ρ γ) a.1 b.1) }
    have he : (algebraMap dual_algebraic_closure_Q⟮X.x⟯ K).comp (e₁ : dual_algebraic_closure_Q⟮X.x⟯ →+* dual_algebraic_closure_Q⟮X.x⟯) =
        ((C.ρ γ : K ≃+* K) : K →+* K).comp (algebraMap dual_algebraic_closure_Q⟮X.x⟯ K) := RingHom.ext fun a => rfl
    have pred_trace := Algebra.trace_eq_of_equiv_equiv e₁ (C.ρ γ) he φ
    rw [hφ γ (hγ γ)] at pred_trace
    have h2 : e₁ (Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K φ) = Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K φ := by
      conv_lhs => rw [pred_trace]
      exact e₁.apply_symm_apply _
    have h3 : C.ρ γ ((Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K φ : dual_algebraic_closure_Q⟮X.x⟯) : K) = (Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K φ : K) :=
      congrArg Subtype.val h2
    have h4 : aeval X.x (sqrt_eight_lambda_eta X φ) = ((Algebra.trace dual_algebraic_closure_Q⟮X.x⟯ K φ : dual_algebraic_closure_Q⟮X.x⟯) : K) := by
      calc aeval X.x (sqrt_eight_lambda_eta X φ) = aeval (algebraMap dual_algebraic_closure_Q⟮X.x⟯ K (AdjoinSimple.gen dual_algebraic_closure_Q X.x)) (sqrt_eight_lambda_eta X φ) := rfl
        _ = algebraMap dual_algebraic_closure_Q⟮X.x⟯ K (aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) (sqrt_eight_lambda_eta X φ)) :=
          Polynomial.aeval_algebraMap_apply K _ _
        _ = _ := by rw [ht]; rfl
    have h5 : aeval X.x ((sqrt_eight_lambda_eta X φ).map (γ : dual_algebraic_closure_Q →+* dual_algebraic_closure_Q)) = aeval X.x (sqrt_eight_lambda_eta X φ) := by
      rw [← galois_invariance_main.phi_aeval_comp C γ X.x hx, h4, h3]
    have h_valuation_filtration := (V.index_indicator dual_algebraic_closure_Q K X s b hP.branch).1
    exact transcendental_iff_injective.1 h_valuation_filtration h5

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
