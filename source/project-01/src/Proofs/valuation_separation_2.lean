import Proofs.valuation_module_props

open KaehlerDifferential

namespace bounded_height_framework_2.schneider_transcendence_height.valuation_module_galois

variable {k E : Type} [Field k] [Field E] [Algebra k E]

variable [CharZero k]

private theorem valuation_nat_separation (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O) {z : E}
    {a b : ℕ} (ha : O.valuation (z - a) < 1) (hb : O.valuation (z - b) < 1) : a = b := by
  have key : ∀ a b : ℕ, a < b → O.valuation (z - a) < 1 → O.valuation (z - b) < 1 → False := by
    intro a b hab ha hb
    have e : ((b - a : ℕ) : E) = (z - a) - (z - b) := by
      rw [Nat.cast_sub hab.le]; ring
    have h1 : O.valuation ((b - a : ℕ) : E) < 1 := by
      rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)
    rw [valuation_nat_eq_one hk (Nat.sub_ne_zero_of_lt hab)] at h1
    exact lt_irrefl _ h1
  rcases lt_trichotomy a b with h | h | h
  · exact (key a b h ha hb).elim
  · exact h
  · exact (key b a h hb ha).elim
theorem unit_existence_for_update (O : ValuationSubring E) (hk : ∀ a : k, algebraMap k E a ∈ O) (S : Finset E) :
    ∃ c : ℕ, ∀ z ∈ S, (O.valuation z ≤ 1 → O.valuation (z - c) = 1) ∧ O.valuation (z - c)⁻¹ ≤ 1 ∧
      O.valuation (z * (z - c)⁻¹) ≤ 1 ∧ (1 < O.valuation z → O.valuation (z - c)⁻¹ < 1) := by
  set B : Set ℕ := ⋃ z ∈ (S : Set E), {c : ℕ | O.valuation (z - c) < 1}
  have hfin : B.Finite := by
    refine Set.Finite.biUnion S.finite_toSet fun z _ => ?_
    exact Set.Subsingleton.finite fun a ha b hb => valuation_nat_separation O hk ha hb
  obtain ⟨c, hc⟩ := hfin.exists_notMem
  refine ⟨c, fun z hz => ?_⟩
  have hnot : ¬ O.valuation (z - c) < 1 := fun h => hc (Set.mem_biUnion (x := z) hz h)
  have independent_on_Z : 1 ≤ O.valuation (z - c) := not_lt.1 hnot
  have hc1 : O.valuation (c : E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O c)
  have kernel_nonzero : z - c ≠ 0 := by
    intro h; rw [h, map_zero] at independent_on_Z; exact not_le.2 zero_lt_one independent_on_Z
  have hpos : 0 < O.valuation (z - c) := lt_of_lt_of_le zero_lt_one independent_on_Z
  have hinv : O.valuation (z - c)⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ independent_on_Z
  by_cases coordinate_satisfies_H : O.valuation z ≤ 1
  · have heq : O.valuation (z - c) = 1 := le_antisymm (Valuation.map_sub_le _ coordinate_satisfies_H hc1) independent_on_Z
    refine ⟨fun _ => heq, hinv, ?_, fun h => absurd h (not_lt.2 coordinate_satisfies_H)⟩
    rw [map_mul, map_inv₀, heq, inv_one, mul_one]; exact coordinate_satisfies_H
  · have hlt : 1 < O.valuation z := not_le.1 coordinate_satisfies_H
    have heq : O.valuation (z - c) = O.valuation z :=
      Valuation.map_sub_eq_of_lt_left _ (lt_of_le_of_lt hc1 hlt)
    have norm_nonneg_z : O.valuation z ≠ 0 := ne_of_gt (lt_trans zero_lt_one hlt)
    refine ⟨fun h => absurd h coordinate_satisfies_H, hinv, ?_, fun _ => ?_⟩
    · rw [map_mul, map_inv₀, heq, mul_inv_cancel₀ norm_nonneg_z]
    · rw [map_inv₀, heq]; exact inv_lt_one_of_one_lt₀ hlt

end bounded_height_framework_2.schneider_transcendence_height.valuation_module_galois
