import Proofs.valuation_wronskian_implications

open KaehlerDifferential

namespace bounded_height_framework.schneider_transcendence_height.valuation_module_galois

variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem valuation_module_smul_closed {O : ValuationSubring E} {S : Set E} {x : E} (hx : x ∈ O) {ω : Ω[E⁄k]}
    (h : ω ∈ kahler_span k O S) : x • ω ∈ kahler_span k O S :=
  (kahler_span k O S).smul_mem ⟨x, hx⟩ h

theorem valuation_of_mem_set {O : ValuationSubring E} {S : Set E} {y : E} (hy : y ∈ S) : log_derivatives k y ∈ kahler_span k O S :=
  Submodule.subset_span ⟨y, hy, rfl⟩

theorem valuation_additive_multiplication {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) : log_derivatives k (x * y) = log_derivatives k x + log_derivatives k y := by
  have h1 : (x * y)⁻¹ * x = y⁻¹ := by field_simp
  have h2 : (x * y)⁻¹ * y = x⁻¹ := by field_simp
  simp only [log_derivatives, Derivation.leibniz, smul_add, smul_smul, h1, h2, add_comm]

theorem valuation_one_zero : log_derivatives k (1 : E) = 0 := by simp [log_derivatives]

theorem valuation_additive_power {x : E} (hx : x ≠ 0) (n : ℕ) : log_derivatives k (x ^ n) = n • log_derivatives k x := by
  induction n with
  | zero => simp [valuation_one_zero]
  | succ n ih => rw [pow_succ, valuation_additive_multiplication (pow_ne_zero n hx) hx, ih, succ_nsmul]

theorem unit_has_valuation_one_genericity_wronskian_valuation {O : ValuationSubring E} {x : E} (hx0 : x ≠ 0) (hx : x ∈ O) (hx' : x⁻¹ ∈ O) :
    O.valuation x = 1 := by
  have h1 := (O.valuation_le_one_iff x).2 hx
  have h2 := (O.valuation_le_one_iff x⁻¹).2 hx'
  rw [map_inv₀] at h2
  have h0 : 0 < O.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx0)
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

theorem valuation_nat_eq_one [CharZero k] {O : ValuationSubring E} (hk : ∀ a : k, algebraMap k E a ∈ O) {n : ℕ}
    (hn : n ≠ 0) : O.valuation (n : E) = 1 := by
  have e1 : (n : E) = algebraMap k E n := (map_natCast _ n).symm
  have e2 : (n : E)⁻¹ = algebraMap k E (n : k)⁻¹ := by rw [map_inv₀, map_natCast]
  have h0 : (n : E) ≠ 0 := e1 ▸ (map_ne_zero (algebraMap k E)).2 (Nat.cast_ne_zero.2 hn)
  exact unit_has_valuation_one_genericity_wronskian_valuation h0 (e1 ▸ hk _) (e2 ▸ hk _)

theorem valuation_module_algebra_map {K : Type} [Field K] [Algebra K E] {O : ValuationSubring E} {a : K}
    (ha : algebraMap K E a ∈ O) : D k E (algebraMap K E a) ∈ kahler_span k O (Set.range (algebraMap K E)) := by
  have key : ∀ b : K, O.valuation (algebraMap K E b) = 1 →
      D k E (algebraMap K E b) ∈ kahler_span k O (Set.range (algebraMap K E)) := by
    intro b hb
    have corollary_Q : algebraMap K E b ≠ 0 := by
      intro h
      rw [h, map_zero] at hb
      exact zero_ne_one hb
    have e : D k E (algebraMap K E b) = algebraMap K E b • log_derivatives k (algebraMap K E b) := by
      simp [log_derivatives, smul_smul, mul_inv_cancel₀ corollary_Q]
    rw [e]
    exact valuation_module_smul_closed ((O.valuation_le_one_iff _).1 hb.le) (valuation_of_mem_set ⟨b, rfl⟩)
  rcases ((O.valuation_le_one_iff _).2 ha).lt_or_eq with h | h
  · have h1 : O.valuation (algebraMap K E (1 + a)) = 1 := by
      rw [map_add, map_one]
      rw [← map_one O.valuation] at h
      rw [Valuation.map_add_eq_of_lt_left _ h, map_one]
    have h2 := key _ h1
    simpa [map_add] using h2
  · exact key a h

end bounded_height_framework.schneider_transcendence_height.valuation_module_galois
