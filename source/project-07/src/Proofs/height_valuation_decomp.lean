module
public import Proofs.log_height_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain Real

private lemma height_one_spectrum_zero_is_zero {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    valuation_log_at v (0 : F) = 0 := by
  simp [valuation_log_at]

private lemma sum_log_plus_le_log_height_height_valuation_decomposition {F : Type} [Field F] [NumberField F] (x : F) :
    (∑ᶠ w : FinitePlace F, log⁺ (w x)) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w x) :=
    Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) (posLog_nonneg)
  linarith

theorem negative_part_log_height_bound_holds (h : finite_place_log_formula_height_valuation_decomposition) : negative_part_log_height_bound := by
  intro F _ _ x
  by_cases hx : x = 0
  · subst hx
    simp only [height_one_spectrum_zero_is_zero, Int.cast_zero, neg_zero, max_self, zero_mul, finsum_zero]
    exact Height.zero_le_logHeight₁ _
  · calc (∑ᶠ v : HeightOneSpectrum (𝓞 F), max 0 (-(valuation_log_at v x : ℝ)) * local_height_weight v)
        = ∑ᶠ v : HeightOneSpectrum (𝓞 F),
            log⁺ (FinitePlace.equivHeightOneSpectrum.symm v x) :=
          finsum_congr fun v ↦ (h F v x hx).symm
      _ = ∑ᶠ w : FinitePlace F, log⁺ (w x) :=
          finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w ↦ log⁺ (w x))
      _ ≤ Height.logHeight₁ x := sum_log_plus_le_log_height_height_valuation_decomposition x

end bounded_height_framework.height_valuation_decomposition
