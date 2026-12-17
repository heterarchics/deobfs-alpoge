module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.nonarchimedean_root_bounds
open diophantine_approximation_height_bounds NumberField Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds

theorem valuation_comap_iff {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) (x : K) :
    1 ≤ (O.comap f).valuation x ↔ 1 ≤ O.valuation (f x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  have h1 : (O.comap f).valuation x ≠ 0 := by simpa using hx
  have h2 : O.valuation (f x) ≠ 0 := by simpa using hx
  rw [← inv_le_one₀ (zero_lt_iff.2 h1), ← inv_le_one₀ (zero_lt_iff.2 h2), ← map_inv₀, ← map_inv₀, ValuationSubring.valuation_le_one_iff,
    ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap, map_inv₀]

theorem valuation_transfer_to_algebraic_closure {K α β : Type} [Field K] [CharZero K] (a : α → K) (b : β → K)
    (c : ℚ) (hc : c ≠ 0) (h : ∀ O : ValuationSubring K, rationals_and_elements_in_valuation_subring O a → ∃ j, 1 ≤ O.valuation (b j))
    (O : ValuationSubring (AlgebraicClosure K)) (h_rationals_in_o : ∀ q : ℚ, (q : AlgebraicClosure K) ∈ O)
    (ha : ∀ i, algebraMap K (AlgebraicClosure K) (a i * c) ∈ O) :
    ∃ j, 1 ≤ O.valuation (algebraMap K (AlgebraicClosure K) (b j)) := by
  have hO : rationals_and_elements_in_valuation_subring (O.comap (algebraMap K (AlgebraicClosure K))) a := by
    refine ⟨fun q => ?_, fun i => ?_⟩
    · rw [ValuationSubring.mem_comap, map_ratCast]
      exact h_rationals_in_o q
    · have hai : algebraMap K (AlgebraicClosure K) (a i) =
          algebraMap K (AlgebraicClosure K) (a i * c) * algebraMap K (AlgebraicClosure K) ((c⁻¹ : ℚ) : K) := by
        rw [← map_mul, mul_assoc, Rat.cast_inv, mul_inv_cancel₀ (Rat.cast_ne_zero.2 hc), mul_one]
      rw [ValuationSubring.mem_comap, hai]
      refine O.mul_mem _ _ (ha i) ?_
      rw [map_ratCast]
      exact h_rationals_in_o _
  obtain ⟨j, hj⟩ := h _ hO
  exact ⟨j, (valuation_comap_iff _ O (b j)).1 hj⟩

end bounded_height_framework.distance_completeness.nonarchimedean_root_bounds
