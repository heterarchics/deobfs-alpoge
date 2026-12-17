module
public import Proofs.abc_quality_growth_bound

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private lemma natAbs_power_le_floor_root {A : ℤ} {Z : ℝ} {k : ℕ} (hk : k ≠ 0)
    (h : ((A.natAbs ^ k : ℕ) : ℝ) ≤ Z) : A.natAbs ≤ ⌊Z ^ (k⁻¹ : ℝ)⌋₊ := by
  apply Nat.le_floor
  push_cast at h
  calc (A.natAbs : ℝ) = ((A.natAbs : ℝ) ^ k) ^ (k⁻¹ : ℝ) :=
        (Real.pow_rpow_inv_natCast (by positivity) hk).symm
    _ ≤ Z ^ (k⁻¹ : ℝ) := Real.rpow_le_rpow (by positivity) h (by positivity)

private lemma integer_interval_cardinality (n : ℕ) : (Finset.Icc (-(n : ℤ)) n).card = 2 * n + 1 := by
  rw [Int.card_Icc]
  omega

private lemma floor_double_plus_one_le_triple {x : ℝ} (hx : 1 ≤ x) : (2 * ⌊x⌋₊ + 1 : ℝ) ≤ 3 * x := by
  have := Nat.floor_le (zero_le_one.trans hx)
  linarith

theorem norm_counting_bound_exponent_5_6_abc_discriminant_gcd_3 : box_cardinality := by
  intro Z morphism_evaluation_at_points S hS
  have hsub : S ⊆ Finset.Icc (-(⌊Z ^ (3⁻¹ : ℝ)⌋₊ : ℤ)) ⌊Z ^ (3⁻¹ : ℝ)⌋₊ ×ˢ
      Finset.Icc (-(⌊Z ^ (2⁻¹ : ℝ)⌋₊ : ℤ)) ⌊Z ^ (2⁻¹ : ℝ)⌋₊ := by
    intro q hq
    have h := hS q hq
    rw [max_cubic_quadratic, Nat.cast_max, max_le_iff] at h
    have hA := natAbs_power_le_floor_root (by norm_num) h.1
    have hB := natAbs_power_le_floor_root (by norm_num) h.2
    push_cast at hA hB
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  have h_z_nonneg : 0 < Z := zero_lt_one.trans_le morphism_evaluation_at_points
  have hcard : (S.card : ℝ) ≤ (2 * ⌊Z ^ (3⁻¹ : ℝ)⌋₊ + 1) * (2 * ⌊Z ^ (2⁻¹ : ℝ)⌋₊ + 1) := by
    have := Finset.card_le_card hsub
    rw [Finset.card_product, integer_interval_cardinality, integer_interval_cardinality] at this
    exact_mod_cast this
  calc (S.card : ℝ) ≤ (3 * Z ^ (3⁻¹ : ℝ)) * (3 * Z ^ (2⁻¹ : ℝ)) :=
        hcard.trans (mul_le_mul (floor_double_plus_one_le_triple (Real.one_le_rpow morphism_evaluation_at_points (by norm_num)))
          (floor_double_plus_one_le_triple (Real.one_le_rpow morphism_evaluation_at_points (by norm_num))) (by positivity)
          (by positivity))
    _ = 9 * Z ^ ((5 : ℝ) / 6) := by
      rw [show (5 : ℝ) / 6 = 3⁻¹ + 2⁻¹ by norm_num, Real.rpow_add h_z_nonneg]
      ring

end valuation_height_bounds_4.abc_discriminant_gcd
