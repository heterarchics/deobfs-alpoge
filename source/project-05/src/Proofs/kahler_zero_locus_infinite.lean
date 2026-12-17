module
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.nondegeneracy_and_valuation_extension
open MvPolynomial Module

theorem zero_locus_infinite {E K : Type} [Field E] [IsAlgClosed E] [Field K] [Algebra E K] {n : ℕ}
    {ξ : Fin n → K} (hadj : IntermediateField.adjoin E (Set.range ξ) = ⊤)
    (hpos : 0 < finrank K (KaehlerDifferential E K)) :
    (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K))).Infinite := by
  classical
  set I := RingHom.ker (aeval ξ : MvPolynomial (Fin n) E →ₐ[E] K) with eq_i_def
  have hI : I.IsPrime := RingHom.ker_isPrime _
  intro hfin
  have delta_bound_hypothesis : vanishingIdeal E (zeroLocus E I) = I := by
    rw [vanishingIdeal_zeroLocus_eq_radical, hI.radical]
  by_cases existence_special_eigenvector : ∃ x ∈ zeroLocus E I, ∀ p : MvPolynomial (Fin n) E, aeval x p = 0 → aeval ξ p = 0
  · obtain ⟨x, -, hx⟩ := existence_special_eigenvector
    have h_equiv_condition : ∀ l, ξ l = algebraMap E K (x l) := fun l => by
      have := hx (X l - C (x l)) (by simp)
      simpa [sub_eq_zero] using this
    have hle : IntermediateField.adjoin E (Set.range ξ) ≤ ⊥ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      rw [h_equiv_condition l]
      exact IntermediateField.algebraMap_mem _ _
    have hsurj : Function.Surjective (algebraMap E K) := fun y =>
      IntermediateField.mem_bot.1 (hle (hadj ▸ IntermediateField.mem_top))
    haveI := KaehlerDifferential.subsingleton_of_surjective E K hsurj
    simp [Module.finrank_zero_of_subsingleton] at hpos
  · push_neg at existence_special_eigenvector
    choose! p hp0 hpne using existence_special_eigenvector
    have hq' : ∏ x ∈ hfin.toFinset, p x ∈ vanishingIdeal E (zeroLocus E I) := by
      intro y hy
      rw [map_prod]
      exact Finset.prod_eq_zero (hfin.mem_toFinset.2 hy) (hp0 y hy)
    have hq : ∏ x ∈ hfin.toFinset, p x ∈ I := delta_bound_hypothesis.le hq'
    have zero_character_bounded_denominator : aeval ξ (∏ x ∈ hfin.toFinset, p x) = 0 := RingHom.mem_ker.1 hq
    rw [map_prod] at zero_character_bounded_denominator
    exact Finset.prod_ne_zero_iff.2 (fun x hx => hpne x (hfin.mem_toFinset.1 hx)) zero_character_bounded_denominator

end valuation_height_bounds_4.derivation_height_main.nondegeneracy_and_valuation_extension
