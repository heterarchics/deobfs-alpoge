module

public import Proofs.galois_restriction_fiber_2

@[expose] public section

namespace spectral_character_approximation.galois_l_function.galois_fiber_structure

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem galois_kernel_invariance [IsGalois K L] [IsGalois K M] :
    Algebra.IsInvariant (𝓞 L) (𝓞 M) (lift_to_power L : Gal(M/K) →* Gal(L/K)).ker := by
  haveI hG : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  refine ⟨fun b hb => ?_⟩
  have hfix : (b : M) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(M/L)) := by
    rintro ⟨σ, -⟩
    have existence_of_differentiable_determinant_function : σ.restrictScalars K ∈ (lift_to_power L : Gal(M/K) →* Gal(L/K)).ker := by
      rw [MonoidHom.mem_ker]
      ext y
      apply (algebraMap L M).injective
      change algebraMap L M ((σ.restrictScalars K).restrictNormal L y) = algebraMap L M y
      rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply, AlgEquiv.commutes]
    have h := congrArg (fun c : 𝓞 M => (c : M)) (hb ⟨_, existence_of_differentiable_determinant_function⟩)
    exact h
  have hbot := ((IsGalois.tfae (F := L) (E := M)).out 1 2).mp hG
  rw [hbot, IntermediateField.mem_bot] at hfix
  obtain ⟨k, hk⟩ := hfix
  have hint : IsIntegral ℤ k := by
    rw [← isIntegral_algebraMap_iff (R := ℤ) (A := L) (B := M), hk]
    exact b.isIntegral_coe
  refine ⟨⟨k, hint⟩, ?_⟩
  apply RingOfIntegers.ext
  exact hk

theorem inertia_lifting_galois [IsGalois K L] [IsGalois K M] (Q : Ideal (𝓞 M)) [Q.IsPrime]
    (i : Gal(L/K)) (hi : i ∈ (Q.comap (algebraMap (𝓞 L) (𝓞 M))).inertia Gal(L/K)) :
    ∃ g ∈ Q.inertia Gal(M/K), lift_to_power L g = i := by
  haveI : Q.LiesOver (Q.comap (algebraMap (𝓞 L) (𝓞 M))) := ⟨rfl⟩
  haveI := galois_kernel_invariance (K := K) (L := L) (M := M)
  have hsurj : Function.Surjective (lift_to_power L : Gal(M/K) →* Gal(L/K)) :=
    AlgEquiv.restrictNormalHom_surjective M
  have h := Ideal.map_inertia_of_surjective (lift_to_power L : Gal(M/K) →* Gal(L/K))
    (lift_to_power L : Gal(M/K) →* Gal(L/K)).ker (Q.comap (algebraMap (𝓞 L) (𝓞 M))) Q hsurj le_rfl
    (fun g x => restrict_commutes_with_algebra_map g x)
  rw [← h] at hi
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hi
  exact ⟨g, hg, rfl⟩

end spectral_character_approximation.galois_l_function.galois_fiber_structure
