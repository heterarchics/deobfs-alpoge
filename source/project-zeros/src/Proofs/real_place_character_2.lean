import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.character_descend_fixed_field
import Proofs.real_place_galoisie_membership

namespace invariant_function_structure

namespace artin_l_frobenius

namespace galois_character_descend

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem real_place_char_value_nontrivial_iff (ψ : Gal(L/K) →* ℂˣ) (v : {v : InfinitePlace K // v.IsReal})
    (φ : L →+* ℂ) (τ : Gal(L/K)) (hφ : φ.comp (algebraMap K L) = v.1.embedding)
    (hτ : ComplexEmbedding.IsConj φ τ) :
    v ∈ complex_places_filter K (fixed_field_of_character_galois_character_descend ψ) ↔ ψ τ ≠ 1 := by
  set M := fixed_field_of_character_galois_character_descend ψ with hM
  set τ' : Gal(M/K) := AlgEquiv.restrictNormalHom M τ with hτ'
  set φ' : M →+* ℂ := φ.comp (algebraMap M L) with hφ'
  have h1 : φ'.comp (algebraMap K M) = v.1.embedding := by
    rw [hφ', RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq K M L, hφ]
  have h2 : ComplexEmbedding.IsConj φ' τ' := by
    unfold ComplexEmbedding.IsConj at hτ ⊢
    ext y
    have hy := congrArg (fun f : L →+* ℂ => f (algebraMap M L y)) hτ
    simp only [ComplexEmbedding.conjugate_coe_eq, RingHom.coe_comp, Function.comp_apply] at hy ⊢
    rw [hφ']
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hy, hτ']
    exact congrArg φ (AlgEquiv.restrictNormal_commutes τ M y).symm
  rw [real_place_membership_iff_gal_nontrivial (K := K) (M := M) v φ' τ' h1 h2]
  rw [← descended_character_compatibility ψ τ, ← hτ']
  exact not_congr ((descended_character_injective ψ).eq_iff' (map_one _)).symm

end

end galois_character_descend

end artin_l_frobenius

end invariant_function_structure
