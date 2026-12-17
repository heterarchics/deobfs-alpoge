module
public import Proofs.arithmetic_progression_product

@[expose] public section

namespace valuation_height_bounds_4

private theorem arithmetic_progression_divisibility_count_valuation_height_bounds_5_3 {q d : ℕ} (n k : ℕ) (hq : 0 < q) (h_fourth_component_3 : q.Coprime d) :
    ∃ c : ℕ, ((Finset.range k).filter (fun i => q ∣ n + i * d)).card =
      k / q + if c % q < k % q then 1 else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨((-(n : ZMod q)) * ↑(ZMod.unitOfCoprime d h_fourth_component_3.symm)⁻¹).val, ?_⟩
  rw [← Nat.count_modEq_card k hq, Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr fun i _ => ?_
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Units.eq_mul_inv_iff_mul_eq,
    ZMod.coe_unitOfCoprime, eq_neg_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [add_comm]

theorem card_arith_progression_divisibility_upper {q d : ℕ} (n k : ℕ) (hq : 0 < q) (h_fourth_component_3 : q.Coprime d) :
    ((Finset.range k).filter (fun i => q ∣ n + i * d)).card ≤ k / q + 1 := by
  obtain ⟨c, hc⟩ := arithmetic_progression_divisibility_count_valuation_height_bounds_5_3 n k hq h_fourth_component_3
  rw [hc]
  split_ifs <;> omega

theorem card_arith_progression_divisibility_lower {q d : ℕ} (n k : ℕ) (hq : 0 < q) (h_fourth_component_3 : q.Coprime d) :
    k / q ≤ ((Finset.range k).filter (fun i => q ∣ n + i * d)).card := by
  obtain ⟨c, hc⟩ := arithmetic_progression_divisibility_count_valuation_height_bounds_5_3 n k hq h_fourth_component_3
  rw [hc]
  exact Nat.le_add_right _ _

end valuation_height_bounds_4
