import Proofs.valuation_wronskian_implications

namespace bounded_height_framework_2.schneider_transcendence_height.galois_valuation_kahler

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem valuation_preserved_by_ring_equiv_le (O : ValuationSubring E) (τ : E ≃ₐ[K] E)
    (hτ : ∀ x, τ x ∈ O ↔ x ∈ O) (a b : E) :
    O.valuation (τ a) ≤ O.valuation (τ b) ↔ O.valuation a ≤ O.valuation b := by
  have h1 : ∀ c d : E, d ≠ 0 → (O.valuation c ≤ O.valuation d ↔ c / d ∈ O) := fun c d hd => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hd)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hb' : τ b ≠ 0 := by simpa using hb
    rw [h1 _ _ hb', h1 _ _ hb, ← map_div₀, hτ]

private theorem valuation_preserved_by_ring_equiv_lt (O : ValuationSubring E) (τ : E ≃ₐ[K] E)
    (hτ : ∀ x, τ x ∈ O ↔ x ∈ O) (a b : E) :
    O.valuation (τ a) < O.valuation (τ b) ↔ O.valuation a < O.valuation b := by
  rw [← not_le, ← not_le, valuation_preserved_by_ring_equiv_le O τ hτ]

theorem valuation_invariant_under_automorphism_galois_valuation_kahler [FiniteDimensional K E] (O : ValuationSubring E) (σ : E ≃ₐ[K] E)
    (hσ : ∀ x, σ x ∈ O ↔ x ∈ O) (x : E) : O.valuation (σ x) = O.valuation x := by
  have house_pow_le_pow_house : ∀ n : ℕ, ∀ y, (σ ^ n) y ∈ O ↔ y ∈ O := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro y; rw [pow_succ, AlgEquiv.mul_apply, ih, hσ]
  have reduce_polynomial_identity_to_S : ∀ n : ℕ, (σ ^ (n + 1)) x = (σ ^ n) (σ x) := fun n => by
    rw [pow_succ, AlgEquiv.mul_apply]
  have hper : (σ ^ orderOf σ) x = x := by rw [pow_orderOf_eq_one]; rfl
  have hpos : 0 < orderOf σ := orderOf_pos σ
  refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp fun h => ?_)
  · have hm : StrictMono fun n : ℕ => O.valuation ((σ ^ n) x) :=
      strictMono_nat_of_lt_succ fun n => by
      simp only [reduce_polynomial_identity_to_S]
      exact (valuation_preserved_by_ring_equiv_lt O _ (house_pow_le_pow_house n) _ _).mpr h
    have := hm hpos
    simp only [hper, pow_zero, AlgEquiv.one_apply] at this
    exact lt_irrefl _ this
  · have hm : StrictAnti fun n : ℕ => O.valuation ((σ ^ n) x) :=
      strictAnti_nat_of_succ_lt fun n => by
      simp only [reduce_polynomial_identity_to_S]
      exact (valuation_preserved_by_ring_equiv_lt O _ (house_pow_le_pow_house n) _ _).mpr h
    have := hm hpos
    simp only [hper, pow_zero, AlgEquiv.one_apply] at this
    exact lt_irrefl _ this

end bounded_height_framework_2.schneider_transcendence_height.galois_valuation_kahler
