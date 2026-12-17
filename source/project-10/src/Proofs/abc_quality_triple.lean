module

public import Proofs.abc_quality_growth_bound

@[expose] public section

namespace valuation_height_bounds_4.abc_discriminant_gcd

private theorem coprime_pair_from_u_v {u v : ℤ} (hu : u ≠ 0) (boolean_component_weight : 0 < v) (hw : u + v ≠ 0)
    (huv : IsCoprime u v) {p : ℕ × ℕ}
    (hp : p = if 0 < u then (u.natAbs, v.natAbs)
      else if 0 < u + v then ((u + v).natAbs, u.natAbs) else (v.natAbs, (u + v).natAbs)) :
    0 < p.1 ∧ 0 < p.2 ∧ p.1.Coprime p.2 ∧
      ((p.1 : ℤ) + p.2) = max (max |u| v) |u + v| ∧
      (p.1 : ℤ) * p.2 * (p.1 + p.2) = |u| * v * |u + v| := by
  obtain ⟨a, b, hab⟩ := huv
  split_ifs at hp with h₁ h₂ <;> subst hp
  · refine ⟨by omega, by omega, Int.isCoprime_iff_gcd_eq_one.mp ⟨a, b, hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_pos h₁, abs_of_pos boolean_component_weight,
        abs_of_pos (by omega : 0 < u + v)]
    omega
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b, a - b, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos h₂]
    · omega
    · ring
  · refine ⟨by omega, by omega,
      Int.isCoprime_iff_gcd_eq_one.mp ⟨b - a, a, by linear_combination hab⟩, ?_, ?_⟩ <;>
      simp only [Int.natCast_natAbs, abs_of_neg (by omega : u < 0), abs_of_pos boolean_component_weight,
        abs_of_neg (by omega : u + v < 0)]
    · omega
    · ring

theorem abc_quality_triple_properties_main : abc_quality_triple_properties := by
  intro A B hA hB hD
  have h4 : (4 * A ^ 3).natAbs = 4 * A.natAbs ^ 3 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have h_exp_lower_bound : (27 * B ^ 2).natAbs = 27 * B.natAbs ^ 2 := by simp [Int.natAbs_mul, Int.natAbs_pow]
  have hg : 0 < discriminant_gcd A B := Nat.gcd_pos_of_pos_left _ (by positivity)
  have h_cond : (0 : ℤ) < discriminant_gcd A B := by exact_mod_cast hg
  have h_val_nonneg : (discriminant_gcd A B : ℤ) ∣ 4 * A ^ 3 := Int.natCast_dvd.mpr (h4 ▸ Nat.gcd_dvd_left _ _)
  have d_le_b : (discriminant_gcd A B : ℤ) ∣ 27 * B ^ 2 := Int.natCast_dvd.mpr (h_exp_lower_bound ▸ Nat.gcd_dvd_right _ _)
  have hu : reduced_a_invariant A B * discriminant_gcd A B = 4 * A ^ 3 := Int.ediv_mul_cancel h_val_nonneg
  have boolean_component_weight : reduced_b_invariant A B * discriminant_gcd A B = 27 * B ^ 2 := Int.ediv_mul_cancel d_le_b
  have hw : (reduced_a_invariant A B + reduced_b_invariant A B) * discriminant_gcd A B = elliptic_curve_discriminant A B := by
    rw [add_mul, hu, boolean_component_weight, elliptic_curve_discriminant]
  have hcop : IsCoprime (reduced_a_invariant A B) (reduced_b_invariant A B) := by
    rw [Int.isCoprime_iff_gcd_eq_one, reduced_a_invariant, reduced_b_invariant, Int.gcd_div h_val_nonneg d_le_b, Int.gcd, h4, h_exp_lower_bound,
      Int.natAbs_natCast]
    exact Nat.div_self hg
  have etale_lifting_3 : 0 < B ^ 2 := lt_of_le_of_ne (sq_nonneg B) (pow_ne_zero 2 hB).symm
  have h_v_pos_2 : 0 < reduced_b_invariant A B := by nlinarith
  have hu0 : reduced_a_invariant A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hu
    exact hA (by simpa using hu.symm)
  have hw0 : reduced_a_invariant A B + reduced_b_invariant A B ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hw
    exact hD hw.symm
  obtain ⟨ha, hb, hab, hsum, H_product_rule⟩ := coprime_pair_from_u_v (p := reduced_invariant_pair A B) hu0 h_v_pos_2 hw0 hcop rfl
  have exists_derivative_operator : |reduced_a_invariant A B| * discriminant_gcd A B = 4 * |A| ^ 3 := by
    rw [← abs_of_pos h_cond, ← abs_mul, hu, abs_mul, abs_pow]
    norm_num
  have ev : reduced_b_invariant A B * discriminant_gcd A B = 27 * |B| ^ 2 := by rw [boolean_component_weight, sq_abs]
  have embed_torsion : |reduced_a_invariant A B + reduced_b_invariant A B| * discriminant_gcd A B = |elliptic_curve_discriminant A B| := by
    rw [← abs_of_pos h_cond, ← abs_mul, hw]
  refine ⟨ha, hb, hab, ?_, ?_⟩ <;> rw [← Nat.cast_inj (R := ℤ)] <;> push_cast
  · rw [hsum, max_mul_of_nonneg _ _ h_cond.le, max_mul_of_nonneg _ _ h_cond.le, exists_derivative_operator, ev, embed_torsion]
  · calc _ = (|reduced_a_invariant A B| * discriminant_gcd A B) * (reduced_b_invariant A B * discriminant_gcd A B) *
          (|reduced_a_invariant A B + reduced_b_invariant A B| * discriminant_gcd A B) := by rw [H_product_rule]; ring
      _ = _ := by rw [exists_derivative_operator, ev, embed_torsion]

end valuation_height_bounds_4.abc_discriminant_gcd
