module

public import Proofs.torsion_x_shift_bound

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve WeierstrassCurve.Affine MvPolynomial

private lemma product_le_one_of_le_one {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

private lemma product_lt_one_strict {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b < 1) :
    a * b < 1 := by
  nlinarith

private lemma product_lt_one_symmetric {a b : ℝ} (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) :
    a * b < 1 := by
  nlinarith

private def nonarchimedean_unit_subring {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (boolean_component_weight : IsNonarchimedean v) : Subring L where
  carrier := {x | v x ≤ 1}
  mul_mem' {a b} ha hb := by
    change v (a * b) ≤ 1
    rw [map_mul]
    exact product_le_one_of_le_one ha (v.nonneg b) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := (boolean_component_weight a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

private lemma nonarchimedean_elliptic_contradiction {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (boolean_component_weight : IsNonarchimedean v) (A B z₀ z₁ : L) (hA : v A ≤ 1) (hB : v B ≤ 1)
    (hΔ : v (-16 * (4 * A ^ 3 + 27 * B ^ 2)) = 1) (hz₀ : v z₀ ≤ 1) (hz₁ : v z₁ ≤ 1)
    (h₀ : v (z₀ ^ 2 - 2 * A * z₀ - 4 * B * z₁ + A ^ 2) < 1)
    (h₁ : v (2 * z₁ * z₀ + 2 * A * z₁ + 4 * B) < 1) (h₂ : v (z₁ ^ 2 - 4 * z₀) < 1) : False := by
  let O := nonarchimedean_unit_subring v boolean_component_weight
  let W' : WeierstrassCurve O := ⟨0, 0, 0, ⟨A, hA⟩, ⟨B, hB⟩⟩
  have c₂ : ((2 : O) : L) = 2 := map_ofNat O.subtype 2
  have c₄ : ((4 : O) : L) = 4 := map_ofNat O.subtype 4
  have h_c_2 : ((8 : O) : L) = 8 := map_ofNat O.subtype 8
  have cast_of_nat_27 : ((27 : O) : L) = 27 := map_ofNat O.subtype 27
  have algebra_map_delta_ne_zero : ((W'.Δ : O) : L) = -16 * (4 * A ^ 3 + 27 * B ^ 2) := by
    simp [W', WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, c₂, c₄, h_c_2, cast_of_nat_27]
    ring
  have kernel_nonzero : ((W'.Δ : O) : L) ≠ 0 := by
    intro h
    rw [algebra_map_delta_ne_zero] at h
    rw [h, map_zero] at hΔ
    exact zero_ne_one hΔ
  have hinv : ((W'.Δ : O) : L)⁻¹ ∈ O := by
    change v _ ≤ 1
    rw [map_inv₀, algebra_map_delta_ne_zero, hΔ, inv_one]
  have : W'.IsElliptic := ⟨⟨⟨W'.Δ, ⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ kernel_nonzero),
    Subtype.ext (inv_mul_cancel₀ kernel_nonzero)⟩, rfl⟩⟩
  have key := congrArg Subtype.val
    (W'.addSubMapCoeff_condition ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] 2)
  rw [Fin.sum_univ_three] at key
  have e₀ : ((eval ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] (W'.addSubMap 0) : O) : L) =
      z₀ ^ 2 - 2 * A * z₀ - 4 * B * z₁ + A ^ 2 := by
    simp [addSubMap, W', WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, c₂, c₄]
  have e₁ : ((eval ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] (W'.addSubMap 1) : O) : L) =
      2 * z₁ * z₀ + 2 * A * z₁ + 4 * B := by
    simp [addSubMap, W', WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, c₂, c₄]
  have e₂ : ((eval ![⟨z₀, hz₀⟩, ⟨z₁, hz₁⟩, 1] (W'.addSubMap 2) : O) : L) = z₁ ^ 2 - 4 * z₀ := by
    simp [addSubMap, c₄]
  simp only [Subring.coe_add, Subring.coe_mul, e₀, e₁, e₂] at key
  have hc : ∀ c : O, v (c : L) ≤ 1 := fun c => c.2
  have small : ∀ (c : O) (f : L), v f < 1 → v ((c : L) * f) < 1 := fun c f hf => by
    rw [map_mul]
    exact product_lt_one_strict (hc c) (v.nonneg f) hf
  have : v (1 : L) < 1 := by
    simp only [Fin.isValue, Matrix.cons_val, OneMemClass.coe_one, one_pow] at key
    rw [← key]
    refine lt_of_le_of_lt (boolean_component_weight _ _) (max_lt (lt_of_le_of_lt (boolean_component_weight _ _) (max_lt ?_ ?_)) ?_)
    · exact small _ _ h₀
    · exact small _ _ h₁
    · exact small _ _ h₂
  simp at this

private lemma add_order_scalar_representative {G : Type*} [AddGroup G] {T : G} {p : ℕ}
    (hT : addOrderOf T = p) (hp : 0 < p) (c : ℤ) (hc : c • T ≠ 0) :
    ∃ k ∈ Finset.Ico 1 p, c • T = k • T := by
  have h0 : 0 ≤ c % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : c % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  have hk : ((c % p).toNat : ℤ) = c % p := Int.toNat_of_nonneg h0
  have heq : c • T = (c % p).toNat • T := by
    rw [← natCast_zsmul, hk, ← mod_addOrderOf_zsmul T c, hT]
  refine ⟨(c % p).toNat, Finset.mem_Ico.2 ⟨?_, by omega⟩, heq⟩
  rcases Nat.eq_zero_or_pos (c % p).toNat with h | h
  · rw [h, zero_smul] at heq
    exact absurd heq hc
  · exact h

private lemma finite_place_natural_number_bound {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (boolean_component_weight : IsNonarchimedean v) (n : ℕ) : v n ≤ 1 :=
  boolean_component_weight.apply_natCast_le_one (by simp) (by simp)

private lemma nonarchimedean_v_six_eq_one {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (boolean_component_weight : IsNonarchimedean v) {p : ℕ} (hp : p.Prime) (p_ge_five : 5 ≤ p) (hvp : v (p : L) < 1) :
    v (6 : L) = 1 := by
  have reduction_coordinate_height_dichotomy : v (6 : L) ≤ 1 := by exact_mod_cast finite_place_natural_number_bound v boolean_component_weight 6
  refine le_antisymm reduction_coordinate_height_dichotomy (not_lt.1 fun hlt => ?_)
  have hnd : ¬ p ∣ 6 := fun hd => by
    have := Nat.le_of_dvd (by norm_num) hd
    interval_cases p
    · norm_num at hd
    · norm_num at hp
  have hcop : Nat.Coprime 6 p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).symm
  obtain ⟨s, t, hst⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have hL : (s : L) * 6 + (t : L) * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → L) hst
  have hint : ∀ n : ℤ, v (n : L) ≤ 1 := fun n =>
    boolean_component_weight.apply_intCast_le_one (by simp) (by simp) (fun a => by simp)
  have : v (1 : L) < 1 := by
    rw [← hL]
    refine lt_of_le_of_lt (boolean_component_weight _ _) (max_lt ?_ ?_) <;> rw [map_mul]
    · exact product_lt_one_strict (hint s) (v.nonneg _) hlt
    · exact product_lt_one_strict (hint t) (v.nonneg _) hvp
  simp at this

private lemma affine_point_decomposition {L : Type} [Field L] {W : WeierstrassCurve L}
    {P : W.toAffine.Point} (hP : P ≠ 0) : ∃ x y h, P = Point.some x y h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨x, y, h, rfl⟩

private lemma x_coordinate_formula {L : Type} [Field L] (W : WeierstrassCurve L) (δ x y : L)
    (h : W.toAffine.Nonsingular x y) :
    x_shift_by_delta W δ (Point.some x y h) = (36 * x + 3 * W.b₂) / δ ^ 2 := by
  simp [x_shift_by_delta, Point.xRep]

theorem x_shift_injectivity_mod_sign_holds : x_shift_injectivity_mod_sign := by
  intro L _ v W δ p T boolean_component_weight hΔ hp p_ge_five hvp hc₄ hδ hT hint a b ha hb h_j_bound_2
  classical
  by_contra kernel_nonzero
  rw [not_or] at kernel_nonzero
  obtain ⟨h_left_ne_zero, right_ne_zero⟩ := kernel_nonzero
  have hX : ∀ c : ℤ, c • T ≠ 0 → v (x_shift_by_delta W δ (c • T)) ≤ 1 := by
    intro c hc
    obtain ⟨k, hk, h_pair_elim⟩ := add_order_scalar_representative hT hp.pos c hc
    rw [h_pair_elim]
    exact hint k hk
  have bound_add_diophantine_approximation_bounds_7 : a • T + b • T ≠ 0 := fun h => right_ne_zero (eq_neg_of_add_eq_zero_left h)
  have hsub : a • T - b • T ≠ 0 := fun h => h_left_ne_zero (sub_eq_zero.mp h)
  have hX₃ := hX (a + b) (by rwa [add_zsmul])
  have h_x4_eq := hX (a - b) (by rwa [sub_zsmul])
  rw [add_zsmul] at hX₃
  rw [sub_zsmul, ← sub_eq_add_neg] at h_x4_eq
  have hX₁ := hX a ha
  have hX₂ := hX b hb
  obtain ⟨t, -, height_one_spectrum_of_maximal⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x (a • T) (b • T)
  obtain ⟨x₁, y₁, h₁, e₁⟩ := affine_point_decomposition ha
  obtain ⟨x₂, y₂, h₂, e₂⟩ := affine_point_decomposition hb
  obtain ⟨x₃, y₃, h₃, e₃⟩ := affine_point_decomposition bound_add_diophantine_approximation_bounds_7
  obtain ⟨x₄, y₄, h₄, e₄⟩ := affine_point_decomposition hsub
  rw [e₃, e₄, e₁, e₂, Point.sym2x_some_some, Point.addSubMap_sym2x_some_some] at height_one_spectrum_of_maximal
  rw [e₁, x_coordinate_formula] at hX₁ h_j_bound_2
  rw [e₂, x_coordinate_formula] at hX₂ h_j_bound_2
  rw [e₃, x_coordinate_formula] at hX₃
  rw [e₄, x_coordinate_formula] at h_x4_eq
  have q₀ := congrFun height_one_spectrum_of_maximal 0
  have q₁ := congrFun height_one_spectrum_of_maximal 1
  have q₂ := congrFun height_one_spectrum_of_maximal 2
  simp only [Fin.isValue, Matrix.smul_cons, smul_eq_mul, Matrix.smul_empty, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at q₀ q₁ q₂
  rw [mul_one] at q₂
  subst q₂
  have h_delta_nonneg : δ ≠ 0 := by
    rintro rfl
    exact hΔ (by rw [← hδ]; ring)
  have h_valuation_eq_6 : 0 < v W.Δ := v.pos hΔ
  have h_ne_zero_9 : v δ ^ 12 = v W.Δ := by rw [← map_pow, hδ]
  have logHeight_nat_bound : ∀ n : ℕ, v (n : L) ≤ 1 := finite_place_natural_number_bound v boolean_component_weight
  set X₁ := (36 * x₁ + 3 * W.b₂) / δ ^ 2 with h_x1_def
  set X₂ := (36 * x₂ + 3 * W.b₂) / δ ^ 2 with x2_def
  set X₃ := (36 * x₃ + 3 * W.b₂) / δ ^ 2 with h_x3_def
  set X₄ := (36 * x₄ + 3 * W.b₂) / δ ^ 2 with def_x4
  set A := -27 * W.c₄ / δ ^ 4 with ha_def_2
  set B := -54 * W.c₆ / δ ^ 6 with b_def
  have hA : v A ≤ 1 := by
    have h_exp_lower_bound : v (27 : L) ≤ 1 := by exact_mod_cast logHeight_nat_bound 27
    have : v A ^ 3 ≤ 1 := by
      rw [ha_def_2, map_div₀, map_mul, v.map_neg, div_pow, map_pow, ← pow_mul, mul_pow,
        show 4 * 3 = 12 by rfl, h_ne_zero_9, div_le_one h_valuation_eq_6]
      calc v 27 ^ 3 * v W.c₄ ^ 3 ≤ 1 * v W.Δ :=
            mul_le_mul (pow_le_one₀ (v.nonneg _) h_exp_lower_bound) hc₄ (by positivity) zero_le_one
        _ = v W.Δ := one_mul _
    exact (pow_le_one_iff_of_nonneg (v.nonneg A) (by norm_num)).1 this
  have hB : v B ≤ 1 := by
    have root_decomposition_last : v (54 : L) ≤ 1 := by exact_mod_cast logHeight_nat_bound 54
    have h_1728_ne_zero : v (1728 : L) ≤ 1 := by exact_mod_cast logHeight_nat_bound 1728
    have c6_ne_zero : v W.c₆ ^ 2 ≤ v W.Δ := by
      have hrel : W.c₆ ^ 2 = W.c₄ ^ 3 + -(1728 * W.Δ) := by linear_combination W.c_relation
      rw [← map_pow, hrel]
      refine (boolean_component_weight _ _).trans (max_le ?_ ?_)
      · rw [map_pow]; exact hc₄
      · rw [v.map_neg, map_mul]
        exact (mul_le_of_le_one_left (v.nonneg _) h_1728_ne_zero)
    have : v B ^ 2 ≤ 1 := by
      rw [b_def, map_div₀, map_mul, v.map_neg, div_pow, map_pow, ← pow_mul, mul_pow,
        show 6 * 2 = 12 by rfl, h_ne_zero_9, div_le_one h_valuation_eq_6]
      calc v 54 ^ 2 * v W.c₆ ^ 2 ≤ 1 * v W.Δ :=
            mul_le_mul (pow_le_one₀ (v.nonneg _) root_decomposition_last) c6_ne_zero (by positivity) zero_le_one
        _ = v W.Δ := one_mul _
    exact (pow_le_one_iff_of_nonneg (v.nonneg B) (by norm_num)).1 this
  have hdisc : v (-16 * (4 * A ^ 3 + 27 * B ^ 2)) = 1 := by
    have hu : δ ^ 12 * (δ ^ 12)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ h_delta_nonneg)
    have : -16 * (4 * A ^ 3 + 27 * B ^ 2) = 6 ^ 12 := by
      rw [ha_def_2, b_def]
      linear_combination (-1259712 / δ ^ 12) * W.c_relation - (6 ^ 12 / δ ^ 12) * hδ +
        6 ^ 12 * hu
    rw [this, map_pow, nonarchimedean_v_six_eq_one v boolean_component_weight hp p_ge_five hvp, one_pow]
  have id₂ : (X₁ + X₂) ^ 2 - 4 * (X₁ * X₂) = (X₁ - X₂) ^ 2 := by ring
  have h_poly_identity_2 : (X₁ * X₂) ^ 2 - 2 * A * (X₁ * X₂) - 4 * B * (X₁ + X₂) + A ^ 2 =
      (X₁ - X₂) ^ 2 * (X₃ * X₄) := by
    rw [h_x1_def, x2_def, h_x3_def, def_x4, ha_def_2, b_def, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    linear_combination (-(36 ^ 4 / δ ^ 8)) * q₀ - (36 ^ 3 * 3 * W.b₂ / δ ^ 8) * q₁ +
      (419904 / δ ^ 8) * W.b_relation
  have id₁ : 2 * (X₁ + X₂) * (X₁ * X₂) + 2 * A * (X₁ + X₂) + 4 * B =
      (X₁ - X₂) ^ 2 * (X₃ + X₄) := by
    rw [h_x1_def, x2_def, h_x3_def, def_x4, ha_def_2, b_def, WeierstrassCurve.c₄, WeierstrassCurve.c₆]
    linear_combination (-(36 ^ 3 / δ ^ 6)) * q₁
  have hsq : v ((X₁ - X₂) ^ 2) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ (v.nonneg _) h_j_bound_2 two_ne_zero
  refine nonarchimedean_elliptic_contradiction v boolean_component_weight A B (X₁ * X₂) (X₁ + X₂) hA hB hdisc ?_ ?_ ?_ ?_ ?_
  · rw [map_mul]; exact product_le_one_of_le_one hX₁ (v.nonneg _) hX₂
  · exact (boolean_component_weight _ _).trans (max_le hX₁ hX₂)
  · rw [h_poly_identity_2, map_mul, map_mul]
    exact product_lt_one_symmetric (v.nonneg _) hsq
      (product_le_one_of_le_one hX₃ (v.nonneg _) h_x4_eq)
  · rw [id₁, map_mul]
    exact product_lt_one_symmetric (v.nonneg _) hsq ((boolean_component_weight _ _).trans (max_le hX₃ h_x4_eq))
  · rw [id₂]; exact hsq

end valuation_height_bounds_4
