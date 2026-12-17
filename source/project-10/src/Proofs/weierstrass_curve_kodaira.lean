module

public import Proofs.p_adic_curve_covering

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

private abbrev example_weierstrass_curve : WeierstrassCurve ℤ := ⟨0, -1, 1, -10, -20⟩

private theorem curve_discriminant_mod_p (p : ℕ) [Fact p.Prime] :
    (example_weierstrass_curve.baseChange ℤ_[p]).Δ = ((-11 ^ 5 : ℤ) : ℤ_[p]) := by
  simp [baseChange, Δ, b₂, b₄, b₆, b₈]
  norm_num

private theorem curve_c4_mod_p (p : ℕ) [Fact p.Prime] :
    (example_weierstrass_curve.baseChange ℤ_[p]).c₄ = ((496 : ℤ) : ℤ_[p]) := by
  simp [baseChange, c₄, b₂, b₄]
  norm_num

private theorem kodaira_type_classification_at_zero_mod_p (p : ℕ) [hp : Fact p.Prime] (h : p ≠ 11) :
    kodaira_type_classification (example_weierstrass_curve.baseChange ℤ_[p]) (.kodaira_type_n 0) := by
  refine ⟨by simp, ?_, Or.inl rfl⟩
  rw [curve_discriminant_mod_p, zero_add, pow_one, ← PadicInt.norm_lt_one_iff_dvd,
    PadicInt.norm_int_lt_one_iff_dvd, dvd_neg]
  intro hd
  exact h ((Nat.prime_dvd_prime_iff_eq hp.out (by norm_num)).1
    (hp.out.dvd_of_dvd_pow (n := 5) (by exact_mod_cast hd)))

private theorem curve_nonsingular_mod_11_at_5 [Fact (Nat.Prime 11)] :
    kodaira_type_classification (example_weierstrass_curve.baseChange ℤ_[11]) (.kodaira_type_n 5) := by
  refine ⟨?_, ?_, Or.inr ?_⟩
  · rw [curve_discriminant_mod_p, PadicInt.pow_p_dvd_int_iff]
    exact ⟨-1, by norm_num⟩
  · rw [curve_discriminant_mod_p, PadicInt.pow_p_dvd_int_iff]
    norm_num
  · rw [curve_c4_mod_p, ← PadicInt.norm_lt_one_iff_dvd, PadicInt.norm_int_lt_one_iff_dvd]
    norm_num

private theorem curve_base_change_idempotent_11 [Fact (Nat.Prime 11)] :
    (example_weierstrass_curve.baseChange ℤ_[11]).baseChange ℚ_[11] = ⟨0, -1, 1, -10, -20⟩ := by
  ext <;> simp [baseChange] <;> rfl

section Points

variable {F : Type*} [Field F] [CharZero F] {W : WeierstrassCurve F}

private theorem point_5_5_nonsingular (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    W.toAffine.Nonsingular 5 5 := by
  subst hW
  rw [Affine.nonsingular_iff, Affine.equation_iff]
  norm_num

variable [DecidableEq F]

private theorem point_5_5_order_5 (hW : W = ⟨0, -1, 1, -10, -20⟩) :
    5 • Affine.Point.some 5 5 (point_5_5_nonsingular hW) = 0 := by
  subst hW
  have hQ : (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.Nonsingular 16 (-61) := by
    rw [Affine.nonsingular_iff, Affine.equation_iff]
    norm_num
  have hy₁ : (5 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 5 5 := by
    simp [Affine.negY]
    norm_num
  have hy₂ : (-61 : F) ≠ (⟨0, -1, 1, -10, -20⟩ : WeierstrassCurve F).toAffine.negY 16 (-61) := by
    simp [Affine.negY]
    norm_num
  have h₂ : Affine.Point.some 5 5 (point_5_5_nonsingular rfl) +
      Affine.Point.some 5 5 (point_5_5_nonsingular rfl) = Affine.Point.some 16 (-61) hQ := by
    rw [Affine.Point.add_self_of_Y_ne hy₁, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₁]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  have h₄ : Affine.Point.some 16 (-61) hQ + .some 16 (-61) hQ =
      -Affine.Point.some 5 5 (point_5_5_nonsingular rfl) := by
    rw [Affine.Point.add_self_of_Y_ne hy₂, Affine.Point.neg_some, Affine.Point.some.injEq,
      Affine.slope_of_Y_ne rfl hy₂]
    simp [Affine.addX, Affine.addY, Affine.negAddY, Affine.negY]
    norm_num
  set P := Affine.Point.some 5 5 (point_5_5_nonsingular (F := F) rfl)
  have h₅ : 5 • P = (P + P) + (P + P) + P := by abel
  rw [h₅, h₂, h₄, neg_add_cancel]

end Points

private theorem curve_mod_11_point_5_5_in_formal_neighborhood [Fact (Nat.Prime 11)] :
    is_in_formal_neighborhood (example_weierstrass_curve.baseChange ℤ_[11]) 5 5 := by
  have hdvd (n : ℕ) (h : 11 ∣ n) : ‖(n : ℚ_[11])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 h
  have eval_sum_result : ((10 : ℤ_[11]) : ℚ_[11]) = 10 := PadicInt.coe_natCast 10
  refine ⟨by simpa using Padic.norm_int_le_one (p := 11) 5, ?_, ?_⟩
  · convert hdvd 11 dvd_rfl using 2
    simp [baseChange]
    norm_num
  · rw [← norm_neg]
    convert hdvd 55 (by norm_num) using 2
    simp [baseChange, eval_sum_result]
    norm_num

private theorem curve_mod_11_conductor_exponent_equals_5 [Fact (Nat.Prime 11)] (hclosed : tate_curve_group_is_closed_valuation_height_bounds_5_2)
    (extended_node_to_base : bounded_by_special_index) : conductor_exponent_at_p (example_weierstrass_curve.baseChange ℤ_[11]) = 5 := by
  classical
  obtain ⟨h₁, h₅⟩ := extended_node_to_base 11 _ 5 curve_nonsingular_mod_11_at_5
  set W := example_weierstrass_curve.baseChange ℤ_[11]
  set H := AddSubgroup.closure (non_nonsingular_reduction_points W)
  have hΔ : W.Δ ≠ 0 := by simp [W, curve_discriminant_mod_p]
  set P := Affine.Point.some 5 5 (point_5_5_nonsingular curve_base_change_idempotent_11)
  have hP : P ∉ H := by
    rw [← SetLike.mem_coe, hclosed 11 W hΔ,
      nonsingular_point_complement W (point_5_5_nonsingular curve_base_change_idempotent_11)]
    exact not_not.2 curve_mod_11_point_5_5_in_formal_neighborhood
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have add_order_eq_n : addOrderOf (P : _ ⧸ H) = 5 := by
    apply addOrderOf_eq_prime
    · rw [← QuotientAddGroup.mk_nsmul, point_5_5_order_5 curve_base_change_idempotent_11,
        QuotientAddGroup.mk_zero]
    · rwa [Ne, QuotientAddGroup.eq_zero_iff]
  have hdvd : 5 ∣ conductor_exponent_at_p W := add_order_eq_n ▸ addOrderOf_dvd_natCard _
  have := Nat.le_of_dvd h₁ hdvd
  simp only [le_max_iff] at h₅
  omega

theorem main_result_conductor_5_chain : conductor_5_chain := by
  intro hclosed extended_node_to_base
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have kernel_nonzero (p : ℕ) [Fact p.Prime] (h : p ≠ 11) :
      conductor_exponent_at_p (example_weierstrass_curve.baseChange ℤ_[p]) = 1 := by
    have := extended_node_to_base p _ 0 (kodaira_type_classification_at_zero_mod_p p h)
    simp only [le_max_iff] at this
    omega
  unfold specific_curve_conductor_eq_5 conductor_product
  rw [finprod_eq_single _ ⟨11, by norm_num⟩]
  · exact curve_mod_11_conductor_exponent_equals_5 hclosed extended_node_to_base
  · rintro ⟨q, hq⟩ hf_result
    have : Fact q.Prime := ⟨hq⟩
    exact kernel_nonzero q fun h => hf_result (Subtype.ext h)

end valuation_height_bounds_4
