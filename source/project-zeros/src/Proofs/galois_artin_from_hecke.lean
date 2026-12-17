import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.artin_l_function
import Proofs.character_descend_fixed_field
import Proofs.frobenius_inertia_restriction
import Proofs.inertia_frobenius_character
import Proofs.inertia_character_trivial
import Proofs.real_place_character_2
import Proofs.hecke_character_construction_2

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

theorem galois_injective_implies_property
    (h : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
      [IsGalois K M] (ψ : Gal(M/K) →* ℂˣ), Function.Injective ψ → conductor_character_property K M ψ) :
    Artin_from_Hecke := by
  intro K L _ _ _ _ _ _ ψ
  classical
  obtain ⟨m, hm, h_diff_det_hyp, h_deformation⟩ :=
    h K (galois_character_descend.fixed_field_of_character_galois_character_descend ψ) (galois_character_descend.character_descend_to_fixed_field ψ) (galois_character_descend.descended_character_injective ψ)
  obtain ⟨c, preservation, h_basis_ext, hc⟩ := galois_character_descend.Hecke_character_construction (galois_character_descend.character_descend_to_fixed_field ψ) hm h_deformation
  refine ⟨c, ?_, ?_⟩
  · intro Q _ σ hσ
    have hpu : (Q.under (𝓞 (galois_character_descend.fixed_field_of_character_galois_character_descend ψ))).under (𝓞 K) = Q.under (𝓞 K) :=
      Ideal.under_under (A := 𝓞 K) (B := 𝓞 (galois_character_descend.fixed_field_of_character_galois_character_descend ψ)) Q
    have hp : (Q.under (𝓞 K)).IsMaximal := inferInstance
    have hp0 : Q.under (𝓞 K) ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
    rw [hc]
    by_cases hI : ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1
    · rw [if_pos hI]
      have hbot := (galois_character_descend.character_trivial_on_inertia_iff ψ Q).1 hI
      have hnr : ¬ has_ramification_above K (galois_character_descend.fixed_field_of_character_galois_character_descend ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, galois_character_descend.inertia_nontrivial_iff_split]
        exact not_not.2 hbot
      have hnle : ¬ m ≤ Q.under (𝓞 K) := fun hle => hnr ((h_diff_det_hyp _ hp).1 hle)
      have hcop : IsCoprime (Q.under (𝓞 K)) m := by
        rw [Ideal.isCoprime_iff_sup_eq]
        by_contra kernel_nonzero_2
        exact hnle (le_sup_right.trans (hp.eq_of_le kernel_nonzero_2 le_sup_left).ge)
      rw [if_pos ⟨hp0, hcop⟩, frobenius_artin_reciprolog_compatibility _ hp hp0]
      have hfr := galois_character_descend.character_frobenius_identity (K := K) (M := galois_character_descend.fixed_field_of_character_galois_character_descend ψ) (galois_character_descend.character_descend_to_fixed_field ψ)
        (Q := Q.under (𝓞 (galois_character_descend.fixed_field_of_character_galois_character_descend ψ)))
        (τ := AlgEquiv.restrictNormalHom (galois_character_descend.fixed_field_of_character_galois_character_descend ψ) σ) (by rwa [hpu])
        (galois_character_descend.arithFrob_preserved_under_restriction (galois_character_descend.fixed_field_of_character_galois_character_descend ψ) hσ)
      rw [hpu] at hfr
      rw [hfr, galois_character_descend.descended_character_compatibility]
    · rw [if_neg hI]
      have hr : has_ramification_above K (galois_character_descend.fixed_field_of_character_galois_character_descend ψ) (Q.under (𝓞 K)) := by
        rw [← hpu, galois_character_descend.inertia_nontrivial_iff_split]
        exact fun hb => hI ((galois_character_descend.character_trivial_on_inertia_iff ψ Q).2 hb)
      have hle := (h_diff_det_hyp _ hp).2 hr
      rw [if_neg]
      rintro ⟨-, hcop⟩
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 hle] at hcop
      exact hp.ne_top hcop
  · intro v φ τ hφ hτ
    rw [h_basis_ext]
    exact galois_character_descend.real_place_char_value_nontrivial_iff ψ v φ τ hφ hτ

end artin_l_frobenius

end invariant_function_structure
