import Mathlib
import Proofs.hecke_character_lseries
import Proofs.hecke_frobenius_ideals
import Proofs.arithmetic_frobenius_restriction
import Proofs.unramified_frobenius_abelian

namespace invariant_function_structure

namespace artin_l_frobenius

open NumberField NumberField.InfinitePlace

noncomputable section

theorem frobenius_frobenius_splitting_compatibility {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_faithful_smul : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) (hab : ∀ a b : Gal(L/K), a * b = b * a)
    (hab' : ∀ a b : Gal(L'/K), a * b = b * a) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hpQ : (Q : 𝓞 K) ∉ p) (h_diff_det_hyp : ¬ has_ramification_above K L p) (h_no_ramification_2 : ¬ has_ramification_above K L' p) :
    (main_conclusion_under_induction K L' p).restrictNormal L = main_conclusion_under_induction K L p ∧ main_conclusion_under_induction K L' p • ζ = ζ ^ Ideal.absNorm p := by
  obtain ⟨P, prime_annihilator_max, h_lies_over_2⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L') p
  have hPp : P.under (𝓞 K) = p := h_lies_over_2.over.symm
  have hσ := unramified_frobenius_is_arith_frob hab' hp h_no_ramification_2 P hPp
  refine ⟨?_, ?_⟩
  · have h1 := frob_restricts_to_frob (F := L) P (main_conclusion_under_induction K L' p) hσ
    have under_eq_p'' : (P.under (𝓞 L)).under (𝓞 K) = p := by
      rw [Ideal.under_under]; exact hPp
    have opaque_X_property_from_group_data := inertia_trivial_unramified_artin_l_frobenius h_diff_det_hyp (P.under (𝓞 L)) under_eq_p''
    have h2 := arith_frob_eq_frobenius hab (P.under (𝓞 L)) opaque_X_property_from_group_data _ h1
    rw [under_eq_p''] at h2
    exact h2.symm
  · have hd : ((Q : ℕ) : 𝓞 L') ∉ P := by
      intro hmem
      apply hpQ
      rw [← hPp, Ideal.mem_comap, map_natCast]
      exact hmem
    have h3 := arith_frob_root_of_unity (main_conclusion_under_induction K L' p) P hσ hζ.pow_eq_one hd
    rw [hPp] at h3
    exact h3

theorem galois_injectivity_from_primitive_root {K L L' : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra K L] [Algebra L L'] [Algebra K L'] [IsScalarTower K L L']
    [IsGalois K L] [IsGalois K L'] {Q : ℕ} {ζ : 𝓞 L'} (hζ : IsPrimitiveRoot ζ Q)
    (h_faithful_smul : ∀ g : Gal(L'/K), (∀ x : L, g (algebraMap L L' x) = algebraMap L L' x) → g • ζ = ζ →
      g = 1) {g h : Gal(L'/K)}
    (hL : g.restrictNormal L = h.restrictNormal L) (hz : g • ζ = h • ζ) : g = h := by
  have hx : ∀ x : L, g (algebraMap L L' x) = h (algebraMap L L' x) := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes, ← AlgEquiv.restrictNormal_commutes, hL]
  have h1 : h⁻¹ * g = 1 := by
    apply h_faithful_smul
    · intro x
      rw [AlgEquiv.mul_apply, hx x, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · rw [mul_smul, hz, inv_smul_smul]
  exact (inv_mul_eq_one.mp h1).symm

end

end artin_l_frobenius

end invariant_function_structure
