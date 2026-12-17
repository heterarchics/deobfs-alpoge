module
public import Proofs.dual_height_implication

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual
open scoped NNReal ENNReal

private theorem alg_hom_injective_via_comp {K L F Ω : Type} [Field K] [Field L] [Algebra K L] [Field F] [Field Ω] [Algebra dual_algebraic_closure_Q F]
    [Algebra dual_algebraic_closure_Q Ω] {a : K →+* dual_algebraic_closure_Q} {ψ : L →+* F} (h : proper_flat_pullback_cover_structure a ψ) {b c : F →ₐ[dual_algebraic_closure_Q] Ω}
    (e : (b : F →+* Ω).comp ψ = (c : F →+* Ω).comp ψ) : b = c := by
  refine AlgHom.coe_ringHom_injective (RingHom.eq_of_eqOn_of_field_closure_eq_top h.2.2 ?_)
  rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
  · exact (b.commutes x).trans (c.commutes x).symm
  · exact RingHom.congr_fun e x

attribute [local irreducible] prime_avoids_spec_image geometrically_integral_proper_over_spec.morphism_group_map in
public theorem main_five_hypotheses_chain_result : five_hypothesis_chain_to_galois_point := by
  intro _ hP hL _ K F _ _ _ A a ψ g h ⟨⟨Φ, _, _, i₁, i₂, μ, P, Q, _, _, p, d, h₁, h₂, h₃, _⟩, ι, R, r₁, r₂⟩
  have up : ∀ {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (b : F →ₐ[dual_algebraic_closure_Q] Ω),
      ((b : F →+* Ω).comp ψ).comp (algebraMap K _) = (algebraMap dual_algebraic_closure_Q Ω).comp a := fun b => by
    rw [RingHom.comp_assoc, h.1, ← RingHom.comp_assoc, b.comp_algebraMap]
  have base : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (l : Ω →ₐ[dual_algebraic_closure_Q] Ω'),
      (l : Ω →+* Ω').comp ((algebraMap dual_algebraic_closure_Q Ω).comp a) = (algebraMap dual_algebraic_closure_Q Ω').comp a := fun l => by
    rw [← RingHom.comp_assoc, l.comp_algebraMap]
  choose pt existence_special_eigenvector uniq using fun (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (b : F →ₐ[dual_algebraic_closure_Q] Ω) => (hL K Ω A _).1 _ (up b)
  have map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (l : Ω →ₐ[dual_algebraic_closure_Q] Ω')
      (b : F →ₐ[dual_algebraic_closure_Q] Ω), A.morphism_group_map (l : Ω →+* Ω') (base l) (pt Ω b) = pt Ω' (l.comp b) := fun l b =>
    uniq _ _ _ (((hL K _ A _).2.2.2 _ _ _ (base l)).2 _ _ (existence_special_eigenvector _ b))
  refine ⟨⟨fun Ω _ _ => .of (A.morphism_group ((algebraMap dual_algebraic_closure_Q Ω).comp a)), fun l => A.morphism_group_map _ (base l), fun b => pt _ b,
    fun b c e => alg_hom_injective_via_comp h (((hL K _ A _).2.1 _ _ (existence_special_eigenvector _ c)).2 _ (by have := existence_special_eigenvector _ b; rwa [e] at this)), map,
    fun {Ω} _ _ b c k => ?_, ι, ?_⟩, fun n φ ν ⟨T, t₁, t₂⟩ e => ?_⟩
  · obtain ⟨l, rfl, rfl⟩ := ((hP F F).2 Ω b c).2.2 Φ i₁ i₂ p k
    refine ⟨l.comp μ, ?_, fun n x hx => ?_⟩
    · change pt Ω _ = pt Ω _ + pt Ω _
      rw [← map, ← map, ← map, ← uniq _ _ _ h₁, ← uniq _ _ _ h₂, ← uniq _ _ _ h₃, map_add]
    · let _ := (i₂ : F →+* Φ).toAlgebra
      let _ := (l.comp i₂ : F →+* Ω).toAlgebra
      exact (d n x hx).map' (⟨(l : Φ →+* Ω), fun _ => rfl⟩ : Φ →ₐ[F] Ω).toLinearMap
        (LinearMap.ker_eq_bot.2 l.injective)
  · change pt F _ = -pt F _
    rw [← uniq _ _ _ r₂, ← uniq _ (AlgHom.id _ _) _ r₁]
  · have m := ((hL K _ A _).2.2.2 F ψ _ h.1).2
    change pt F _ = n • pt F _
    rw [← uniq _ (AlgHom.id _ _) _ (m _ _ t₁), ← map_nsmul]
    exact (uniq _ ν _ (by rw [show (ν : F →+* F).comp ψ = ψ.comp φ from RingHom.ext e]; exact m _ _ t₂)).symm

end bounded_height_framework.gaussian_theta_transformations.valuation_independence_main_theorems
