module
public import Mathlib

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivations_and_power_series_independence

private theorem valuation_minimal_element_exists {K : Type} [Field K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (h : ∃ x : K, x ≠ 0 ∧ v x < 1) :
    ∃ w : K, w ≠ 0 ∧ v w < 1 ∧ ∀ y : K, y ≠ 0 → v y < 1 → v y ≤ v w := by
  have hP : ∀ y : K, y ≠ 0 → ∃ n : ℤ,
      v y = ((Multiplicative.ofAdd n : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    intro y hy
    obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.1 ((Valuation.ne_zero_iff v).2 hy)
    exact ⟨Multiplicative.toAdd a, ha.symm⟩
  obtain ⟨m, ⟨w, hw0, hw1, h_wm_formula⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun n : ℤ => ∃ x : K, x ≠ 0 ∧ v x < 1 ∧
      v x = ((Multiplicative.ofAdd n : Multiplicative ℤ) : WithZero (Multiplicative ℤ)))
    ⟨0, fun z ⟨x, _, hx1, hxz⟩ => by
      rw [hxz, ← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero,
        Multiplicative.ofAdd_lt] at hx1
      exact hx1.le⟩
    (by
      obtain ⟨x, hx0, hx1⟩ := h
      obtain ⟨n, hn⟩ := hP x hx0
      exact ⟨n, x, hx0, hx1, hn⟩)
  refine ⟨w, hw0, hw1, fun y hy0 hy1 => ?_⟩
  obtain ⟨n, hn⟩ := hP y hy0
  rw [hn, h_wm_formula, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact hmax n ⟨y, hy0, hy1, hn⟩

theorem derivation_adjustment_existence_derivations_and_power_series_independence {K : Type} [Field K] [CharZero K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (B : Set K) (d : Derivation ℚ K K) (q : K)
    (hB : ∀ b ∈ B, v (q * d b) < 1) (hx : ∀ x : K, x ≠ 0 → v x < 1 → v (q * (d x / x)) = 1) :
    ∃ δ : Derivation ℚ K K,
      (∀ b ∈ B, v (δ b) ≤ 1) ∧ ∀ x : K, x ≠ 0 → v x < 1 → 1 < v (δ x / x) := by
  by_cases h : ∃ x : K, x ≠ 0 ∧ v x < 1
  swap
  · push Not at h
    exact ⟨0, fun b _ => by simp, fun x hx0 hx1 => absurd hx1 (not_lt.2 (h x hx0))⟩
  obtain ⟨w, hw0, hw1, h_wt_bound⟩ := valuation_minimal_element_exists v h
  have hvw : 0 < v w := zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 hw0)
  refine ⟨(q / w) • d, fun b hb => ?_, fun x hx0 hx1 => ?_⟩
  · have e : ((q / w) • d) b = q * d b / w := by rw [Derivation.smul_apply, smul_eq_mul]; ring
    rw [e, map_div₀, div_le_one₀ hvw]
    by_cases hq : q * d b = 0
    · simp [hq]
    · exact h_wt_bound _ hq (hB b hb)
  · have e : ((q / w) • d) x / x = q * (d x / x) / w := by
      rw [Derivation.smul_apply, smul_eq_mul]; ring
    rw [e, map_div₀, hx x hx0 hx1, one_div, one_lt_inv₀ hvw]
    exact hw1

end valuation_height_bounds_4.derivations_and_power_series_independence
