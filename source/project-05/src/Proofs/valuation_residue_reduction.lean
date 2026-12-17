module
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
namespace valuation_residue_reduction

variable {E : Type} [Field E] (O : ValuationSubring E)

open Classical in
def reduce (a : E) : IsLocalRing.ResidueField O :=
  if h : a ∈ O then IsLocalRing.residue O ⟨a, h⟩ else 0

theorem reduce_eq_residue_of_mem {a : E} (h : a ∈ O) : reduce O a = IsLocalRing.residue O ⟨a, h⟩ := by
  unfold reduce
  rw [dif_pos h]

theorem reduce_eq_residue (a : O) : reduce O a = IsLocalRing.residue O a := reduce_eq_residue_of_mem O a.2

theorem reduce_add_valuation_residue_reduction {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a + b) = reduce O a + reduce O b := by
  rw [reduce_eq_residue_of_mem O (add_mem ha hb), reduce_eq_residue_of_mem O ha, reduce_eq_residue_of_mem O hb, ← map_add]
  rfl

theorem reduce_sub_valuation_residue_reduction {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a - b) = reduce O a - reduce O b := by
  rw [reduce_eq_residue_of_mem O (sub_mem ha hb), reduce_eq_residue_of_mem O ha, reduce_eq_residue_of_mem O hb, ← map_sub]
  rfl

theorem reduce_mul_valuation_residue_reduction {a b : E} (ha : a ∈ O) (hb : b ∈ O) : reduce O (a * b) = reduce O a * reduce O b := by
  rw [reduce_eq_residue_of_mem O (mul_mem ha hb), reduce_eq_residue_of_mem O ha, reduce_eq_residue_of_mem O hb, ← map_mul]
  rfl

theorem reduce_pow {a : E} (ha : a ∈ O) (n : ℕ) : reduce O (a ^ n) = reduce O a ^ n := by
  rw [reduce_eq_residue_of_mem O (pow_mem ha n), reduce_eq_residue_of_mem O ha, ← map_pow]
  rfl

theorem reduce_eq_zero_iff_valuation_lt_one {a : E} (ha : a ∈ O) : reduce O a = 0 ↔ O.valuation a < 1 := by
  rw [reduce_eq_residue_of_mem O ha, IsLocalRing.residue_eq_zero_iff]
  exact ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩

theorem reduce_eq_iff_valuation_lt_one {a b : E} (ha : a ∈ O) (hb : b ∈ O) :
    reduce O a = reduce O b ↔ O.valuation (a - b) < 1 := by
  rw [← sub_eq_zero, ← reduce_sub_valuation_residue_reduction O ha hb, reduce_eq_zero_iff_valuation_lt_one O (sub_mem ha hb)]

theorem exists_unit_with_given_residue {c : IsLocalRing.ResidueField O} (hc : c ≠ 0) :
    ∃ u : E, O.valuation u = 1 ∧ reduce O u = c := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
  exact ⟨a, (ValuationSubring.valuation_eq_one_iff O a).1 ((IsLocalRing.residue_ne_zero_iff_isUnit a).1 hc),
    reduce_eq_residue O a⟩

end valuation_residue_reduction
end valuation_height_bounds_4.derivation_height_main
