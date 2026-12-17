import Proofs.empty_module_5

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Val

open Filter Topology
open scoped NNReal

namespace nonarchimedean_absolute_value

variable {k : Type} [Field k]

theorem nat_sum_power_bound (v : AbsoluteValue k ℝ) (frame_derivative_formula : ∀ n : ℕ, v n ≤ 1) (a b : k) (n : ℕ) :
    v (a + b) ^ n ≤ (n + 1) * max (v a) (v b) ^ n := by
  have hM : 0 ≤ max (v a) (v b) := le_max_of_le_left (v.nonneg a)
  rw [← map_pow, add_pow]
  calc v (∑ m ∈ Finset.range (n + 1), a ^ m * b ^ (n - m) * (n.choose m : k))
      ≤ ∑ m ∈ Finset.range (n + 1), v (a ^ m * b ^ (n - m) * (n.choose m : k)) :=
        AbsoluteValue.sum_le v _ _
    _ ≤ ∑ _m ∈ Finset.range (n + 1), max (v a) (v b) ^ n := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [map_mul, map_mul, map_pow, map_pow]
        have h1 : v a ^ m ≤ max (v a) (v b) ^ m :=
          pow_le_pow_left₀ (v.nonneg a) (le_max_left _ _) m
        have h2 : v b ^ (n - m) ≤ max (v a) (v b) ^ (n - m) :=
          pow_le_pow_left₀ (v.nonneg b) (le_max_right _ _) _
        have h12 : v a ^ m * v b ^ (n - m) ≤ max (v a) (v b) ^ m * max (v a) (v b) ^ (n - m) :=
          mul_le_mul h1 h2 (pow_nonneg (v.nonneg b) _) (pow_nonneg hM _)
        calc v a ^ m * v b ^ (n - m) * v (n.choose m : k)
            ≤ max (v a) (v b) ^ m * max (v a) (v b) ^ (n - m) * 1 :=
              mul_le_mul h12 (frame_derivative_formula _) (v.nonneg _) (mul_nonneg (pow_nonneg hM _) (pow_nonneg hM _))
          _ = max (v a) (v b) ^ n := by rw [mul_one, ← pow_add, Nat.add_sub_cancel' hmn]
    _ = (n + 1) * max (v a) (v b) ^ n := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

theorem absolute_value_add_le_max (v : AbsoluteValue k ℝ) (frame_derivative_formula : ∀ n : ℕ, v n ≤ 1) (a b : k) :
    v (a + b) ≤ max (v a) (v b) := by
  refine le_of_not_gt fun h => ?_
  set M := max (v a) (v b)
  set x := v (a + b)
  have hM : 0 ≤ M := le_max_of_le_left (v.nonneg a)
  have hx : 0 < x := hM.trans_lt h
  have zero_character_bounded_denominator : 0 ≤ M / x := div_nonneg hM hx.le
  have integral_valued_implies_bounded_denominator : M / x < 1 := (div_lt_one hx).mpr h
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (M / x) ^ n) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one zero_character_bounded_denominator integral_valued_implies_bounded_denominator
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one zero_character_bounded_denominator integral_valued_implies_bounded_denominator
    simpa [add_mul] using h1.add h2
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds one_pos)).exists
  have key := nat_sum_power_bound v frame_derivative_formula a b n
  rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hx n)] at hn
  linarith

def absolute_value_to_valuation (v : AbsoluteValue k ℝ) (frame_derivative_formula : ∀ n : ℕ, v n ≤ 1) : Valuation k ℝ≥0 where
  toFun a := ⟨v a, v.nonneg a⟩
  map_zero' := NNReal.eq (map_zero v)
  map_one' := NNReal.eq (map_one v)
  map_mul' a b := NNReal.eq (map_mul v a b)
  map_add_le_max' a b := by
    refine le_max_iff.mpr ?_
    rcases le_total (v a) (v b) with hab | hab
    · exact Or.inr ((absolute_value_add_le_max v frame_derivative_formula a b).trans (max_le hab le_rfl))
    · exact Or.inl ((absolute_value_add_le_max v frame_derivative_formula a b).trans (max_le le_rfl hab))

end nonarchimedean_absolute_value

theorem bounded_absolute_value_lifts_to_valuation_valuation_main_theorems_2 : bounded_absolute_value_lifts_to_valuation_prop := by
  intro k _ v frame_derivative_formula
  exact ⟨nonarchimedean_absolute_value.absolute_value_to_valuation v frame_derivative_formula, rfl⟩

end bounded_height_framework.scheme_height_bounds.Val
