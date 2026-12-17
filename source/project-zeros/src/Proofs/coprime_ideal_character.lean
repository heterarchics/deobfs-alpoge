import Mathlib
import Proofs.hecke_character_lseries
import Proofs.height_one_rh_property
import Proofs.artin_l_function_characters
import Proofs.character_agreement_equality
import Proofs.hecke_character_frobenius_2
import Proofs.prime_ideal_coprime_detection

namespace invariant_function_structure.hecke_characters_and_lseries

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

omit [NumberField K] in
private lemma maximal_ideal_coprime (p m : Ideal (𝓞 K)) (hp : p.IsMaximal) (hm : ¬ m ≤ p) :
    IsCoprime p m := by
  refine Ideal.isCoprime_iff_sup_eq.mpr ?_
  by_contra kernel_nonzero_2
  exact hm (le_sup_right.trans_eq (hp.eq_of_le kernel_nonzero_2 le_sup_left).symm)

private lemma unit_at_coprime_prime (c e f : HeckeCharacter K)
    (he : ∀ I, e.toFun I = c.toFun I * f.toFun I) (hp : e.is_trivial) (p : Ideal (𝓞 K))
    (pm_intertwining : p.IsMaximal) (hle : ¬ c.modulus * f.modulus ≤ p) :
    c.toFun p * f.toFun p = 1 ∧ c.toFun p ≠ 0 := by
  have hp0 : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField pm_intertwining (RingOfIntegers.not_isField K)
  have h1 : ¬ c.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
  have h2 : ¬ f.modulus ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
  have hc : c.toFun p ≠ 0 := fun h ↦ ((c.eq_zero_iff p hp0).mp h) (maximal_ideal_coprime p c.modulus pm_intertwining h1)
  have hf : f.toFun p ≠ 0 := fun h ↦ ((f.eq_zero_iff p hp0).mp h) (maximal_ideal_coprime p f.modulus pm_intertwining h2)
  have kernel_nonzero_2 : e.toFun p ≠ 0 := by rw [he]; exact mul_ne_zero hc hf
  have hcop : IsCoprime p e.modulus := by
    by_contra h
    exact kernel_nonzero_2 ((e.eq_zero_iff p hp0).mpr h)
  refine ⟨?_, hc⟩
  rw [← he]
  exact hp p hp0 hcop

open scoped Classical in
theorem filter_card_eq_indicator (hr : Artin_from_Hecke) (hhk : Hecke_functional_equation_and_growth)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → HeckeCharacter K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (smooth_sum_bound_property.choose_artin_l_function hr χ).toFun I) :
    ((smooth_sum_bound_property.all_characters_finset K K').filter fun χ ↦ (d χ).is_trivial).card = if c'.is_trivial then 1 else 0 := by
  have key : ∀ χ, (d χ).is_trivial → ∃ a : Ideal (𝓞 K), a ≠ ⊥ ∧ ∀ p : Ideal (𝓞 K),
      p.IsMaximal → ¬ a ≤ p →
        c.toFun p * (smooth_sum_bound_property.choose_artin_l_function hr χ).toFun p = 1 ∧ c.toFun p ≠ 0 := by
    intro χ hχ
    refine ⟨c.modulus * (smooth_sum_bound_property.choose_artin_l_function hr χ).modulus, ?_, fun p hp hle ↦
      unit_at_coprime_prime c (d χ) _ (hd χ) hχ p hp hle⟩
    rw [Ne, Ideal.mul_eq_bot, not_or]
    exact ⟨c.modulus_ne_bot, (smooth_sum_bound_property.choose_artin_l_function hr χ).modulus_ne_bot⟩
  split_ifs with h
  · obtain ⟨χ, hχ⟩ := exists_character_with_property_hecke_characters_and_lseries hr hhk hab c c' hc' d hd h
    rw [Finset.card_eq_one]
    refine ⟨χ, ?_⟩
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hψ⟩
      obtain ⟨a, ha, ha'⟩ := key χ hχ
      obtain ⟨b, hb, hb'⟩ := key ψ hψ
      refine character_equality_from_agreement hr hab ψ χ (a * b) ?_ fun p hp hle ↦ ?_
      · rw [Ne, Ideal.mul_eq_bot, not_or]
        exact ⟨ha, hb⟩
      · have h1 : ¬ a ≤ p := fun h ↦ hle (Ideal.mul_le_left.trans h)
        have h2 : ¬ b ≤ p := fun h ↦ hle (Ideal.mul_le_right.trans h)
        obtain ⟨e1, n1⟩ := ha' p hp h1
        obtain ⟨e2, -⟩ := hb' p hp h2
        exact mul_left_cancel₀ n1 (e2.trans e1.symm)
    · rintro rfl
      exact ⟨by simp [smooth_sum_bound_property.all_characters_finset], hχ⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro χ _ hχ
    obtain ⟨a, ha, ha'⟩ := key χ hχ
    exact h (hecke_character_product_property hr hhk hab c c' hc' χ a ha
      fun p hp hap ↦ (ha' p hp hap).1)

end

end invariant_function_structure.hecke_characters_and_lseries
