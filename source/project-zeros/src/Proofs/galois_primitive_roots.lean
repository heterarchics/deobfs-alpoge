import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.primitive_root_galois_ext

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

theorem galois_extension_with_primitive_roots {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] {Q₁ Q₂ : ℕ} (hQ₁ : Q₁.Prime) (hQ₂ : Q₂.Prime) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : Algebra K M)
      (_ : IsScalarTower K L M) (_ : IsGalois K M) (ζ₁ ζ₂ : 𝓞 M), IsPrimitiveRoot ζ₁ Q₁ ∧
      IsPrimitiveRoot ζ₂ Q₂ ∧
      (∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
        g • ζ₂ = ζ₂ → g = 1) ∧
      ∀ p : Ideal (𝓞 K), p.IsMaximal → (Q₁ : 𝓞 K) ∉ p → (Q₂ : 𝓞 K) ∉ p → ¬ has_ramification_above K L p →
        ¬ has_ramification_above K M p := by
  classical
  obtain ⟨L₁, _, _, _, _, _, hG₁, ζ, hζ, field_ext_prop, h_last_component_39⟩ :=
    primitive_root_galois_extension (K := K) (L := L) hQ₁
  obtain ⟨M, _, _, _, _, _, hG₂, ζ₂, hζ₂, h_bound_result_3, h_zeta_bound⟩ :=
    primitive_root_galois_extension (K := K) (L := L₁) hQ₂
  have : NeZero Q₁ := ⟨hQ₁.ne_zero⟩
  let algebra_comp : Algebra L M := ((algebraMap L₁ M).comp (algebraMap L L₁)).toAlgebra
  have h_extend_scalars_2 : ∀ x : L, algebraMap L M x = algebraMap L₁ M (algebraMap L L₁ x) := fun _ => rfl
  have h_extra_param_2 : IsScalarTower K L M := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [h_extend_scalars_2, ← IsScalarTower.algebraMap_apply K L L₁, ← IsScalarTower.algebraMap_apply K L₁ M]
  let f : 𝓞 L₁ →+* M := (algebraMap L₁ M).comp (algebraMap (𝓞 L₁) L₁)
  have hf : Function.Injective f :=
    (algebraMap L₁ M).injective.comp (FaithfulSMul.algebraMap_injective (𝓞 L₁) L₁)
  have hμ : IsPrimitiveRoot (f ζ) Q₁ := hζ.map_of_injective hf
  refine ⟨M, inferInstance, inferInstance, algebra_comp, inferInstance, h_extra_param_2, hG₂, hμ.toInteger, ζ₂,
    hμ.toInteger_isPrimitiveRoot, hζ₂, ?_, ?_⟩
  · intro g g_in_closure hg₁ hg₂
    have h₁ : g (f ζ) = f ζ := congrArg Subtype.val hg₁
    have hres : g.restrictNormal L₁ = 1 := by
      apply field_ext_prop
      · intro x
        apply (algebraMap L₁ M).injective
        rw [AlgEquiv.restrictNormal_commutes, ← h_extend_scalars_2, g_in_closure, h_extend_scalars_2]
      · apply Subtype.ext
        apply (algebraMap L₁ M).injective
        change algebraMap L₁ M (g.restrictNormal L₁ (ζ : L₁)) = algebraMap L₁ M (ζ : L₁)
        rw [AlgEquiv.restrictNormal_commutes]
        exact h₁
    apply h_bound_result_3 g _ hg₂
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, hres]
    rfl
  · intro p hp h₁ h₂ hL
    exact h_zeta_bound p hp h₂ (h_last_component_39 p hp h₁ hL)

end

end artin_l_frobenius

end invariant_function_structure
