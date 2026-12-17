module
public import Proofs.embedding_sum_valuation
public import Proofs.finite_place_valuation

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem finrank_mul_height_eq_logHeight {L : Type} [Field L] [NumberField L] (x : L) :
    (finrank ℚ L : ℝ) * ht x =
      ∑ σ : L →+* ℂ, log⁺ ‖σ x‖ +
        ∑ᶠ v : HeightOneSpectrum (𝓞 L),
          max 0 (-(valuation_log_at v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hd : (finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [ht, mul_div_cancel₀ _ hd, NumberField.logHeight₁_eq, sum_embeddings_eq_sum_infinite_places_valuation_height_bounds_5,
    finite_place_sum_reindex_valuation_height_bounds_5_2]
  simp only [finite_place_logplus_formula]

end valuation_height_bounds_4
