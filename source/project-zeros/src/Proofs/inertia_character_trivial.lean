import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.character_descend_fixed_field
import Proofs.frobenius_inertia_restriction
import Proofs.frobenius_uniqueness

namespace invariant_function_structure

namespace artin_l_frobenius

namespace galois_character_descend

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem character_trivial_on_inertia_iff (ψ : Gal(L/K) →* ℂˣ) (Q : Ideal (𝓞 L)) [Q.IsMaximal] :
    (∀ g ∈ Q.inertia Gal(L/K), ψ g = 1) ↔
      (Q.under (𝓞 (fixed_field_of_character_galois_character_descend ψ))).inertia Gal(↥(fixed_field_of_character_galois_character_descend ψ)/K) = ⊥ := by
  constructor
  · intro h
    have hinv : Algebra.IsInvariant (𝓞 (fixed_field_of_character_galois_character_descend ψ)) (𝓞 L) ψ.ker := by
      refine ⟨fun x hx => ?_⟩
      have hmem : (x : L) ∈ fixed_field_of_character_galois_character_descend ψ := by
        rw [IntermediateField.mem_fixedField_iff]
        intro g hg
        have := congrArg (fun y : 𝓞 L => (y : L)) (hx ⟨g, hg⟩)
        exact this
      have hint : IsIntegral ℤ (⟨(x : L), hmem⟩ : fixed_field_of_character_galois_character_descend ψ) :=
        (isIntegral_algHom_iff ((fixed_field_of_character_galois_character_descend ψ).val.restrictScalars ℤ)
          (fixed_field_of_character_galois_character_descend ψ).val.injective).mp x.2
      exact ⟨⟨⟨(x : L), hmem⟩, hint⟩, rfl⟩
    have existence_of_differentiable_determinant_function : ψ.ker ≤ (AlgEquiv.restrictNormalHom (fixed_field_of_character_galois_character_descend ψ)).ker := by
      intro g hg
      rw [MonoidHom.mem_ker] at hg ⊢
      apply descended_character_injective ψ
      rw [descended_character_compatibility, hg, map_one]
    have hf : ∀ (g : Gal(L/K)) (x : 𝓞 (fixed_field_of_character_galois_character_descend ψ)),
        algebraMap (𝓞 (fixed_field_of_character_galois_character_descend ψ)) (𝓞 L) (AlgEquiv.restrictNormalHom (fixed_field_of_character_galois_character_descend ψ) g • x) =
          g • algebraMap (𝓞 (fixed_field_of_character_galois_character_descend ψ)) (𝓞 L) x := by
      intro g x
      apply Subtype.ext
      exact AlgEquiv.restrictNormal_commutes g (fixed_field_of_character_galois_character_descend ψ) (x : fixed_field_of_character_galois_character_descend ψ)
    have key := Ideal.map_inertia_of_surjective (AlgEquiv.restrictNormalHom (fixed_field_of_character_galois_character_descend ψ)) ψ.ker
      (Q.under (𝓞 (fixed_field_of_character_galois_character_descend ψ))) Q (AlgEquiv.restrictNormalHom_surjective L) existence_of_differentiable_determinant_function hf
    rw [eq_bot_iff]
    intro τ hτ
    rw [← key] at hτ
    obtain ⟨g, hg, rfl⟩ := hτ
    rw [Subgroup.mem_bot]
    apply descended_character_injective ψ
    rw [descended_character_compatibility, h g hg, map_one]
  · intro h g hg
    have h1 := inertia_preserved_under_restriction (fixed_field_of_character_galois_character_descend ψ) hg
    rw [h, Subgroup.mem_bot] at h1
    rw [← descended_character_compatibility, h1, map_one]

end

end galois_character_descend

end artin_l_frobenius

end invariant_function_structure
