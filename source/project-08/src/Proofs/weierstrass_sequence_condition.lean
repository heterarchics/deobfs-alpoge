module
public import Proofs.elliptic_division_polynomial
public import Proofs.elliptic_functional_equations

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve Polynomial
open scoped Polynomial.Bivariate
open scoped Classical

section Sequence

variable {K : Type} [Field K]

private def weierstrass_sequence_condition {W : WeierstrassCurve K} (w : ℤ → K) (x : K) (P : W.toAffine.Point)
    (n : ℤ) : Prop :=
  (n • P = 0 ↔ w n = 0) ∧ (w n ≠ 0 → (n • P).xRep 0 = x - w (n + 1) * w (n - 1) / w n ^ 2)

private lemma affine_point_sum_diff_x_coord {W : WeierstrassCurve K} {x₁ y₁ x₂ y₂ : K}
    (h₁ : W.toAffine.Nonsingular x₁ y₁) (h₂ : W.toAffine.Nonsingular x₂ y₂) (hx : x₁ ≠ x₂) :
    (Affine.Point.some x₁ y₁ h₁ + Affine.Point.some x₂ y₂ h₂).xRep 0 +
        (Affine.Point.some x₁ y₁ h₁ - Affine.Point.some x₂ y₂ h₂).xRep 0 =
      (2 * (x₁ + x₂) * (x₁ * x₂) + W.b₂ * (x₁ * x₂) + W.b₄ * (x₁ + x₂) + W.b₆) /
        (x₁ - x₂) ^ 2 := by
  rw [Affine.Point.xRep_add_of_X_ne h₁ h₂ hx, Affine.Point.xRep_sub_of_X_ne h₁ h₂ hx]
  simp only [Matrix.cons_val_zero]
  have e₁ := h₁.1
  have e₂ := h₂.1
  rw [Affine.equation_iff] at e₁ e₂
  have hd : (x₁ - x₂) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
  rw [← add_div, div_left_inj' hd]
  simp only [b₂, b₄, b₆]
  linear_combination 2 * e₁ + 2 * e₂

private lemma affine_point_x_coord_valuation_height_bounds_5_2 {W : WeierstrassCurve K} {x y : K} (h : W.toAffine.Nonsingular x y) :
    (Affine.Point.some x y h).xRep 0 = x := by
  simp

private lemma weierstrass_sequence_induction_step {W : WeierstrassCurve K} {x y : K}
    (h : W.toAffine.Nonsingular x y) (w : ℤ → K) (β γ : K)
    (hβ : β ≠ 0) (h_weierstrass_eq_2 : β ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)
    (period_matrix_col0 : w 1 = 1) (between_points_inequality : w 2 = β) (weight_vector_root_height_bounds_3_3 : w 3 = γ)
    (h_recurrence : ∀ m, w (m + 2) * w (m - 2) = β ^ 2 * w (m + 1) * w (m - 1) - γ * w m ^ 2)
    (cons : ∀ m, w (m + 2) * w (m - 1) ^ 2 + w (m - 2) * w (m + 1) ^ 2 =
      (6 * x ^ 2 + W.b₂ * x + W.b₄) * w (m + 1) * w m * w (m - 1) - β ^ 2 * w m ^ 3)
    (n : ℤ) (hn : 2 ≤ n)
    (ih : ∀ j : ℤ, 0 ≤ j → j ≤ n → weierstrass_sequence_condition w x (Affine.Point.some x y h) j) :
    weierstrass_sequence_condition w x (Affine.Point.some x y h) (n + 1) := by
  set P := Affine.Point.some x y h with hP
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hxP : P.xRep 0 = x := affine_point_x_coord_valuation_height_bounds_5_2 h
  have hsucc : ∀ m : ℤ, (m + 1) • P = m • P + P := fun m => by rw [add_zsmul, one_zsmul]
  have hpred : ∀ m : ℤ, (m - 1) • P = m • P - P := fun m => by
    rw [sub_zsmul, one_zsmul, sub_eq_add_neg]
  have two_p_ne_zero : (2 : ℤ) • P = P + P := two_zsmul P
  have c2 := ih 2 (by norm_num) hn
  have h_closed_ball_prop : P + P ≠ 0 := by
    rw [← two_p_ne_zero]
    exact fun h0 => hβ (by rw [← between_points_inequality]; exact c2.1.mp h0)
  have cn := ih n (by omega) le_rfl
  have taylor_uniqueness_implies_cardinality_inequality := ih (n - 1) (by omega) (by omega)
  by_cases hA : (n - 1) • P = 0
  ·
    have h_remaining_assumption : n • P = P := by
      rw [show n = n - 1 + 1 by ring, hsucc, hA, zero_add]
    have h_w_at_n_minus_one : w (n - 1) = 0 := taylor_uniqueness_implies_cardinality_inequality.1.mp hA
    have hn2 : n ≠ 2 := by
      rintro rfl
      have h1 : ((2 : ℤ) - 1) • P = P := by norm_num
      exact hP0 (h1 ▸ hA)
    have hn3 : n ≠ 3 := by
      rintro rfl
      norm_num at hA
      exact h_closed_ball_prop (by rw [← two_p_ne_zero]; exact hA)
    have s2_computable := ih (n - 2) (by omega) (by omega)
    have avg_point_eq := ih (n - 3) (by omega) (by omega)
    have hP2 : (n - 2) • P = -P := by
      rw [show n - 2 = n - 1 - 1 by ring, hpred, hA, zero_sub]
    have h_theta : (n - 3) • P = -(P + P) := by
      rw [show n - 3 = n - 1 - 2 by ring, sub_zsmul, hA, two_p_ne_zero, zero_add]
    have exists_lift_with_decomposition : w (n - 2) ≠ 0 := fun h0 => (neg_ne_zero.mpr hP0) (hP2 ▸ s2_computable.1.mpr h0)
    have h_decomp_5 : w (n - 3) ≠ 0 := fun h0 => (neg_ne_zero.mpr h_closed_ball_prop) (h_theta ▸ avg_point_eq.1.mpr h0)
    have hwn : w n ≠ 0 := fun h0 => hP0 (h_remaining_assumption ▸ cn.1.mpr h0)
    have s1 := h_recurrence (n - 1)
    rw [show n - 1 + 2 = n + 1 by ring, show n - 1 - 2 = n - 3 by ring,
      show n - 1 + 1 = n by ring, show n - 1 - 1 = n - 2 by ring, h_w_at_n_minus_one] at s1
    have s2 := h_recurrence n
    rw [h_w_at_n_minus_one] at s2
    have ceiling_quotient_formula := cons (n - 2)
    rw [show n - 2 + 2 = n by ring, show n - 2 - 1 = n - 3 by ring,
      show n - 2 - 2 = n - 4 by ring, show n - 2 + 1 = n - 1 by ring, h_w_at_n_minus_one] at ceiling_quotient_formula
    have w_j_eq_val : w (n + 1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at s1
      have : β ^ 2 * w n * w (n - 2) = 0 := by linear_combination -s1
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hβ) hwn) exists_lift_with_decomposition this
    have h_succ_smul : (n + 1) • P = P + P := by rw [hsucc, h_remaining_assumption]
    refine ⟨⟨fun h0 => absurd (h_succ_smul ▸ h0) h_closed_ball_prop, fun h0 => absurd h0 w_j_eq_val⟩, fun _ => ?_⟩
    rw [h_succ_smul, ← two_p_ne_zero, c2.2 (by rw [between_points_inequality]; exact hβ), show (2 : ℤ) + 1 = 3 by norm_num,
      show (2 : ℤ) - 1 = 1 by norm_num, show n + 1 + 1 = n + 2 by ring,
      show n + 1 - 1 = n by ring, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3]
    have e2 : w (n + 2) = -γ * w n ^ 2 / w (n - 2) := by
      field_simp
      linear_combination s2
    have e1 : w (n + 1) = β ^ 2 * w n * w (n - 2) / w (n - 3) := by
      field_simp
      linear_combination s1
    have e0 : w n = -β ^ 2 * w (n - 2) ^ 3 / w (n - 3) ^ 2 := by
      field_simp
      linear_combination ceiling_quotient_formula
    rw [e2, e1, e0]
    field_simp
  by_cases hB : n • P = 0
  ·
    have hwn : w n = 0 := cn.1.mp hB
    have hP1 : (n - 1) • P = -P := by rw [hpred, hB, zero_sub]
    have h_w_at_n_minus_one : w (n - 1) ≠ 0 := fun h0 => (neg_ne_zero.mpr hP0) (hP1 ▸ taylor_uniqueness_implies_cardinality_inequality.1.mpr h0)
    have k := cons (n - 1)
    rw [show n - 1 + 2 = n + 1 by ring, show n - 1 - 1 = n - 2 by ring,
      show n - 1 - 2 = n - 3 by ring, show n - 1 + 1 = n by ring, hwn] at k
    have w_j_eq_val : w (n + 1) ≠ 0 := by
      intro h0
      rw [h0] at k
      have : β ^ 2 * w (n - 1) ^ 3 = 0 := by linear_combination k
      exact mul_ne_zero (pow_ne_zero 2 hβ) (pow_ne_zero 3 h_w_at_n_minus_one) this
    have h_succ_smul : (n + 1) • P = P := by rw [hsucc, hB, zero_add]
    refine ⟨⟨fun h0 => absurd (h_succ_smul ▸ h0) hP0, fun h0 => absurd h0 w_j_eq_val⟩, fun _ => ?_⟩
    rw [h_succ_smul, hxP, show n + 1 - 1 = n by ring, hwn]
    simp
  ·
    have hwn : w n ≠ 0 := fun h0 => hB (cn.1.mpr h0)
    have h_w_at_n_minus_one : w (n - 1) ≠ 0 := fun h0 => hA (taylor_uniqueness_implies_cardinality_inequality.1.mpr h0)
    have xn1 := taylor_uniqueness_implies_cardinality_inequality.2 h_w_at_n_minus_one
    rw [show n - 1 + 1 = n by ring, show n - 1 - 1 = n - 2 by ring] at xn1
    by_cases hC : (n + 1) • P = 0
    · have h_remaining_assumption : n • P = -P := by
        rw [hsucc] at hC
        exact eq_neg_of_add_eq_zero_left hC
      have symplectic_block_embed := cn.2 hwn
      rw [h_remaining_assumption, Affine.Point.xRep_neg, hxP] at symplectic_block_embed
      have w_j_eq_val : w (n + 1) = 0 := by
        have h0 : w (n + 1) * w (n - 1) / w n ^ 2 = 0 := by linear_combination symplectic_block_embed
        rcases div_eq_zero_iff.mp h0 with h0 | h0
        · exact (mul_eq_zero.mp h0).resolve_right h_w_at_n_minus_one
        · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h0) hwn
      exact ⟨⟨fun _ => w_j_eq_val, fun _ => hC⟩, fun h0 => absurd w_j_eq_val h0⟩
    · rcases hQ : n • P with _ | ⟨symplectic_block_embed, implies_real_condition, hn'⟩
      · exact absurd (by rw [hQ]; rfl) hB
      have cn_membership := cn.2 hwn
      rw [hQ, affine_point_x_coord_valuation_height_bounds_5_2] at cn_membership
      have coord_ne_zero : symplectic_block_embed ≠ x := by
        intro hx
        rcases (Affine.Point.X_eq_iff (h₁ := hn') (h₂ := h)).mp hx with h0 | h0
        · apply hA
          rw [hpred, hQ, h0, sub_self]
        · apply hC
          rw [hsucc, hQ, h0, neg_add_cancel]
      have w_j_eq_val : w (n + 1) ≠ 0 := by
        intro h0
        apply coord_ne_zero
        rw [cn_membership, h0]
        simp
      refine ⟨⟨fun h0 => absurd h0 hC, fun h0 => absurd h0 w_j_eq_val⟩, fun _ => ?_⟩
      have hsum := affine_point_sum_diff_x_coord hn' h coord_ne_zero
      rw [← hQ, ← hsucc, ← hpred, xn1] at hsum
      have cod_restrict_ring_hom := cons n
      have e : w (n - 2) = ((6 * x ^ 2 + W.b₂ * x + W.b₄) * w (n + 1) * w n * w (n - 1) -
          (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) * w n ^ 3 -
            w (n + 2) * w (n - 1) ^ 2) / w (n + 1) ^ 2 := by
        rw [← h_weierstrass_eq_2]
        field_simp
        linear_combination cod_restrict_ring_hom
      have hd : symplectic_block_embed - x = -(w (n + 1) * w (n - 1)) / w n ^ 2 := by rw [cn_membership]; ring
      rw [show n + 1 + 1 = n + 2 by ring, show n + 1 - 1 = n by ring]
      rw [hd, cn_membership, e] at hsum
      rw [eq_sub_of_add_eq hsum]
      field_simp
      ring


private lemma division_polynomial_beta_nonzero {W : WeierstrassCurve K} {x y : K}
    (h : W.toAffine.Nonsingular x y) (w : ℤ → K) (β γ : K)
    (h_degree_bound_19 : β = 2 * y + W.a₁ * x + W.a₃) (hβ : β ≠ 0)
    (h_weierstrass_eq_2 : β ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆)
    (hγ : γ = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈)
    (kronecker_delta_index : w 0 = 0) (period_matrix_col0 : w 1 = 1) (between_points_inequality : w 2 = β) (weight_vector_root_height_bounds_3_3 : w 3 = γ) (w_odd_symmetry : ∀ m, w (-m) = -w m)
    (h_recurrence : ∀ m, w (m + 2) * w (m - 2) = β ^ 2 * w (m + 1) * w (m - 1) - γ * w m ^ 2)
    (cons : ∀ m, w (m + 2) * w (m - 1) ^ 2 + w (m - 2) * w (m + 1) ^ 2 =
      (6 * x ^ 2 + W.b₂ * x + W.b₄) * w (m + 1) * w m * w (m - 1) - β ^ 2 * w m ^ 3)
    (n : ℤ) : weierstrass_sequence_condition w x (Affine.Point.some x y h) n := by
  set P := Affine.Point.some x y h with hP
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hxP : P.xRep 0 = x := affine_point_x_coord_valuation_height_bounds_5_2 h
  have hy : y ≠ W.toAffine.negY x y := by
    intro e
    apply hβ
    rw [h_degree_bound_19]
    simp only [Affine.negY] at e
    linear_combination e
  have def_set_F_generators : weierstrass_sequence_condition w x P 2 := by
    have hq : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := h_weierstrass_eq_2 ▸ pow_ne_zero 2 hβ
    have h_closed_ball_prop : (2 : ℤ) • P ≠ 0 := by
      rw [two_zsmul, Affine.Point.add_self_of_Y_ne hy]
      exact Affine.Point.some_ne_zero _
    refine ⟨⟨fun h0 => absurd h0 h_closed_ball_prop,
      fun h0 => absurd (between_points_inequality ▸ h0) hβ⟩, fun _ => ?_⟩
    rw [two_zsmul, Affine.Point.xRep_add_self_of_Y_ne h hy, show (2 : ℤ) + 1 = 3 by norm_num,
      show (2 : ℤ) - 1 = 1 by norm_num, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, h_weierstrass_eq_2, hγ]
    simp only [Matrix.cons_val_zero]
    rw [show 4 * x ^ 3 + W.toAffine.b₂ * x ^ 2 + 2 * W.toAffine.b₄ * x + W.toAffine.b₆ =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ from rfl, mul_one, eq_sub_iff_add_eq,
      ← add_div, div_eq_iff hq]
    ring
  have nat : ∀ k : ℕ, weierstrass_sequence_condition w x P k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k, ih with
      | 0, _ => exact ⟨by simp [kronecker_delta_index], fun h0 => absurd kronecker_delta_index h0⟩
      | 1, _ =>
        refine ⟨by simp [period_matrix_col0, hP0], fun _ => ?_⟩
        simp [hxP, kronecker_delta_index]
      | 2, _ => exact def_set_F_generators
      | k + 3, ih =>
        have := weierstrass_sequence_induction_step h w β γ hβ h_weierstrass_eq_2 period_matrix_col0 between_points_inequality weight_vector_root_height_bounds_3_3 h_recurrence cons ((k + 2 : ℕ) : ℤ)
          (by push_cast; omega) (fun j hj0 hjk => by
            obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
            exact ih i (by omega))
        rw [show ((k + 3 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring]
        exact this
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact nat k
  · have c := nat k
    refine ⟨by rw [neg_zsmul, neg_eq_zero, w_odd_symmetry, neg_eq_zero]; exact c.1, fun hw => ?_⟩
    have hwk : w k ≠ 0 := fun h0 => hw (by rw [w_odd_symmetry, h0, neg_zero])
    rw [neg_zsmul, Affine.Point.xRep_neg, c.2 hwk, show -(k : ℤ) + 1 = -((k : ℤ) - 1) by ring,
      show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring, w_odd_symmetry, w_odd_symmetry, w_odd_symmetry]
    ring

private lemma division_polynomial_beta_zero {W : WeierstrassCurve K} {x y : K}
    (h : W.toAffine.Nonsingular x y) (w : ℤ → K) (β γ : K)
    (h_degree_bound_19 : β = 2 * y + W.a₁ * x + W.a₃) (hβ : β = 0) (hγ : γ ≠ 0)
    (period_matrix_col0 : w 1 = 1) (weight_vector_root_height_bounds_3_3 : w 3 = γ) (w_odd_symmetry : ∀ m, w (-m) = -w m)
    (even_m_w_zero : ∀ m, Even m → w m = 0)
    (h_recurrence : ∀ m, w (m + 2) * w (m - 2) = β ^ 2 * w (m + 1) * w (m - 1) - γ * w m ^ 2)
    (n : ℤ) : weierstrass_sequence_condition w x (Affine.Point.some x y h) n := by
  set P := Affine.Point.some x y h with hP
  have hP0 : P ≠ 0 := Affine.Point.some_ne_zero h
  have hxP : P.xRep 0 = x := affine_point_x_coord_valuation_height_bounds_5_2 h
  have hy : y = W.toAffine.negY x y := by
    simp only [Affine.negY]
    linear_combination h_degree_bound_19.symm.trans hβ
  have h_closed_ball_prop : P + P = 0 := Affine.Point.add_self_of_Y_eq hy
  have h_odd_nonzero : ∀ k : ℕ, w (2 * k + 1) ≠ 0 ∧ w (2 * k + 3) ≠ 0 := by
    intro k
    induction k with
    | zero => exact ⟨by simp [period_matrix_col0], by simp [weight_vector_root_height_bounds_3_3, hγ]⟩
    | succ k ih =>
      refine ⟨by rw [show 2 * ((k + 1 : ℕ) : ℤ) + 1 = 2 * k + 3 by push_cast; ring]; exact ih.2,
        ?_⟩
      have s := h_recurrence (2 * k + 3)
      rw [show (2 * k + 3 : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) + 3 by push_cast; ring,
        show (2 * k + 3 : ℤ) - 2 = 2 * k + 1 by ring, hβ] at s
      intro h0
      rw [h0, zero_mul] at s
      have : γ * w (2 * k + 3) ^ 2 = 0 := by linear_combination s
      exact mul_ne_zero hγ (pow_ne_zero 2 ih.2) this
  have hodd : ∀ m : ℤ, ¬ Even m → w m ≠ 0 := by
    intro m hm
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hm
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg j
    · exact (h_odd_nonzero k).1
    · rcases k with _ | k
      · simpa using (h_odd_nonzero 0).1
      · have e : 2 * -((k + 1 : ℕ) : ℤ) + 1 = -(2 * k + 1) := by push_cast; ring
        rw [e, w_odd_symmetry, neg_ne_zero]
        exact (h_odd_nonzero k).1
  have embed_extended_into_augmented : ∀ m : ℤ, m • P = 0 ↔ Even m := by
    intro m
    obtain ⟨j, rfl | rfl⟩ := Int.even_or_odd' m
    · simp only [even_two_mul, iff_true]
      rw [two_mul, add_zsmul, ← zsmul_add, h_closed_ball_prop, zsmul_zero]
    · simp only [Int.not_even_two_mul_add_one, iff_false]
      rw [add_zsmul, two_mul, add_zsmul, ← zsmul_add, h_closed_ball_prop, zsmul_zero, zero_add, one_zsmul]
      exact hP0
  refine ⟨(embed_extended_into_augmented n).trans ⟨even_m_w_zero n, fun h0 => by_contra fun hn => hodd n hn h0⟩, fun hw => ?_⟩
  have hn : ¬ Even n := fun he => hw (even_m_w_zero n he)
  have h_remaining_assumption : n • P = P := by
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hn
    rw [add_zsmul, two_mul, add_zsmul, ← zsmul_add, h_closed_ball_prop, zsmul_zero, zero_add, one_zsmul]
  have hw1 : w (n + 1) = 0 := even_m_w_zero _ (by
    obtain ⟨j, rfl⟩ := Int.not_even_iff_odd.mp hn
    exact ⟨j + 1, by ring⟩)
  rw [h_remaining_assumption, hxP, hw1]
  ring

end Sequence

section section_name_18

private lemma normEDS_two_three_two_identity (n : ℕ) : normEDS (2 : ℤ) 3 2 n = n := by
  induction n using normEDSRec with
  | zero => simp
  | one => simp
  | two => simp
  | three => simp
  | four => norm_num [normEDS_four]
  | even m h1 h2 h3 h4 h5 =>
    have e := normEDS_even (b := (2 : ℤ)) (c := 3) (d := 2) ((m : ℤ) + 3)
    push_cast at h1 h2 h3 h4 h5 ⊢
    rw [show (m : ℤ) + 3 - 1 = m + 2 by ring, show (m : ℤ) + 3 + 2 = m + 5 by ring,
      show (m : ℤ) + 3 - 2 = m + 1 by ring, show (m : ℤ) + 3 + 1 = m + 4 by ring,
      h1, h2, h3, h4, h5] at e
    refine mul_right_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
    rw [e]
    ring
  | odd m h1 h2 h3 h4 =>
    have e := normEDS_odd (b := (2 : ℤ)) (c := 3) (d := 2) ((m : ℤ) + 2)
    push_cast at h1 h2 h3 h4 ⊢
    rw [show (m : ℤ) + 2 + 2 = m + 4 by ring, show (m : ℤ) + 2 - 1 = m + 1 by ring,
      show (m : ℤ) + 2 + 1 = m + 3 by ring, h1, h2, h3, h4] at e
    rw [e]
    ring

private noncomputable abbrev normEDS_polynomial_instance : ℤ → MvPolynomial (Fin 3) ℤ :=
  normEDS (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 4)

private lemma normEDS_polynomial_nonzero {n : ℤ} (hn : n ≠ 0) : normEDS_polynomial_instance n ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval ![(2 : ℤ), 3, 6]) h0
  rw [map_normEDS] at h1
  norm_num at h1
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [normEDS_two_three_two_identity] at h1
    exact hn (by exact_mod_cast h1)
  · rw [normEDS_neg, normEDS_two_three_two_identity, neg_eq_zero] at h1
    exact hn (by rw [neg_eq_zero]; exact_mod_cast h1)

private def conservation_law_predicate {R : Type} [CommRing R] (w : ℤ → R) (b k : R) (n : ℤ) : Prop :=
  w (n + 2) * w (n - 1) ^ 2 + w (n - 2) * w (n + 1) ^ 2 =
    k * w (n + 1) * w n * w (n - 1) - b ^ 2 * w n ^ 3

private lemma normEDS_polynomial_satisfies_conservation
    (hS : ∀ (R : Type) [CommRing R] (b c d : R) (m : ℤ),
      normEDS b c d (m + 2) * normEDS b c d (m - 2) =
        b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2)
    (n : ℤ) : conservation_law_predicate normEDS_polynomial_instance (MvPolynomial.X 0) (MvPolynomial.X 2) n := by
  have h_recurrence := hS (MvPolynomial (Fin 3) ℤ) (MvPolynomial.X 0) (MvPolynomial.X 1)
    (MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 ^ 4)
  have step : ∀ N : ℤ, normEDS_polynomial_instance (N - 1) ≠ 0 →
      conservation_law_predicate normEDS_polynomial_instance (MvPolynomial.X 0) (MvPolynomial.X 2) N →
      conservation_law_predicate normEDS_polynomial_instance (MvPolynomial.X 0) (MvPolynomial.X 2) (N + 1) := by
    intro N hN hs
    unfold conservation_law_predicate at hs ⊢
    apply mul_left_cancel₀ hN
    have apply_single_index := h_recurrence (N + 1)
    have schwarz_lemma_monotonicity := h_recurrence N
    rw [show N + 1 + 2 = N + 3 by ring, show N + 1 - 2 = N - 1 by ring,
      show N + 1 + 1 = N + 2 by ring, show N + 1 - 1 = N by ring] at apply_single_index ⊢
    linear_combination normEDS_polynomial_instance N ^ 2 * apply_single_index + normEDS_polynomial_instance (N + 2) * hs -
      normEDS_polynomial_instance (N + 1) ^ 2 * schwarz_lemma_monotonicity
  have nat : ∀ k : ℕ, conservation_law_predicate normEDS_polynomial_instance (MvPolynomial.X 0) (MvPolynomial.X 2) k := by
    intro k
    induction k with
    | zero =>
      unfold conservation_law_predicate
      simp [normEDS_neg]
    | succ k ih =>
      rcases k with _ | k
      · unfold conservation_law_predicate
        norm_num [normEDS_neg]
      rcases k with _ | k
      · unfold conservation_law_predicate
        norm_num [normEDS_four]
        ring
      have := step ((k + 2 : ℕ) : ℤ) (normEDS_polynomial_nonzero (by push_cast; omega)) ih
      rw [show ((k + 2 + 1 : ℕ) : ℤ) = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring]
      exact this
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · exact nat k
  · have s := nat k
    unfold conservation_law_predicate at s ⊢
    rw [show -(k : ℤ) + 2 = -((k : ℤ) - 2) by ring, show -(k : ℤ) - 1 = -((k : ℤ) + 1) by ring,
      show -(k : ℤ) - 2 = -((k : ℤ) + 2) by ring, show -(k : ℤ) + 1 = -((k : ℤ) - 1) by ring]
    simp only [normEDS_neg]
    linear_combination -s

private lemma normEDS_general_conservation
    (hS : ∀ (R : Type) [CommRing R] (b c d : R) (m : ℤ),
      normEDS b c d (m + 2) * normEDS b c d (m - 2) =
        b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2)
    {R : Type} [CommRing R] (b c k : R) (n : ℤ) :
    conservation_law_predicate (normEDS b c (c * k - b ^ 4)) b k n := by
  have s := congrArg (MvPolynomial.aeval (R := ℤ) ![b, c, k]) (normEDS_polynomial_satisfies_conservation hS n)
  simp only [map_add, map_sub, map_mul, map_pow, map_normEDS, MvPolynomial.aeval_X] at s
  simpa [conservation_law_predicate] using s

end section_name_18


section step_function_structure_matrix_step_filtration_foundations

variable {K : Type} [Field K] (W : WeierstrassCurve K) (x y : K)

private noncomputable def psi_eval_as_normEDS (n : ℤ) : K :=
  normEDS (2 * y + W.a₁ * x + W.a₃) (W.Ψ₃.eval x) (W.preΨ₄.eval x) n

private lemma psi_eval_equals_normEDS (n : ℤ) : (W.ψ n).evalEval x y = psi_eval_as_normEDS W x y n := by
  have := map_normEDS (b := W.ψ₂) (c := C W.Ψ₃) (d := C W.preΨ₄)
    (f := (evalRingHom x).comp (evalRingHom (C y))) n
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, eval_C] at this
  rw [psi_eval_as_normEDS, ← Affine.evalEval_polynomialY]
  exact this

private lemma adjoin_root_eval_well_defined {f g : K[X][Y]}
    (hfg : AdjoinRoot.mk W.toAffine.polynomial f = AdjoinRoot.mk W.toAffine.polynomial g)
    (he : W.toAffine.Equation x y) : f.evalEval x y = g.evalEval x y := by
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_mk.mp hfg
  have h0 : W.toAffine.polynomial.evalEval x y = 0 := he
  rw [← sub_eq_zero, ← evalEval_sub, hc, evalEval_mul, h0, zero_mul]

private lemma psiSq_eval_equals_psi_squared (he : W.toAffine.Equation x y) (n : ℤ) :
    (W.ΨSq n).eval x = psi_eval_as_normEDS W x y n ^ 2 := by
  have h1 := Affine.CoordinateRing.mk_Ψ_sq W n
  rw [← Affine.CoordinateRing.mk_ψ, ← map_pow] at h1
  have h2 := adjoin_root_eval_well_defined W x y h1 he
  rw [evalEval_pow, evalEval_C, psi_eval_equals_normEDS] at h2
  exact h2.symm

private lemma phi_eval_formula (he : W.toAffine.Equation x y) (n : ℤ) :
    (W.Φ n).eval x = x * psi_eval_as_normEDS W x y n ^ 2 -
      psi_eval_as_normEDS W x y (n + 1) * psi_eval_as_normEDS W x y (n - 1) := by
  have h1 := adjoin_root_eval_well_defined W x y (Affine.CoordinateRing.mk_φ W n) he
  rw [evalEval_C, WeierstrassCurve.φ, evalEval_sub, evalEval_mul, evalEval_mul, evalEval_pow,
    evalEval_C, eval_X, psi_eval_equals_normEDS, psi_eval_equals_normEDS, psi_eval_equals_normEDS] at h1
  exact h1.symm

private lemma beta_squared_expansion (he : W.toAffine.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  rw [Affine.equation_iff] at he
  simp only [b₂, b₄, b₆]
  linear_combination 4 * he

private lemma psi3_eval_expansion :
    W.Ψ₃.eval x = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  simp only [Ψ₃, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat]

private lemma prePsi4_eval_formula (he : W.toAffine.Equation x y) :
    W.preΨ₄.eval x = W.Ψ₃.eval x * (6 * x ^ 2 + W.b₂ * x + W.b₄) -
      (2 * y + W.a₁ * x + W.a₃) ^ 4 := by
  have h4 : (2 * y + W.a₁ * x + W.a₃) ^ 4 =
      (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) ^ 2 := by
    rw [← beta_squared_expansion W x y he]
    ring
  rw [h4, psi3_eval_expansion]
  simp only [preΨ₄, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat, b₂, b₄, b₆,
    b₈]
  ring

private lemma nonsingular_psi3_nonzero (h : W.toAffine.Nonsingular x y)
    (hβ : 2 * y + W.a₁ * x + W.a₃ = 0) : W.Ψ₃.eval x ≠ 0 := by
  rw [Affine.nonsingular_iff] at h
  obtain ⟨he, hn⟩ := h
  rw [Affine.equation_iff] at he
  have hX : W.a₁ * y ≠ 3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ := by
    rcases hn with hn | hn
    · exact hn
    · exact absurd (by linear_combination hβ) hn
  have key : W.Ψ₃.eval x = -(W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) ^ 2 := by
    rw [psi3_eval_expansion]
    simp only [b₂, b₄, b₆, b₈]
    linear_combination ((W.a₁ ^ 2 + 2 * W.a₂) * y - W.a₁ * W.a₂ * x - W.a₁ * W.a₄ +
      W.a₂ * W.a₃ + 3 * W.a₃ * x + 6 * x * y) * hβ + (-W.a₁ ^ 2 - 4 * W.a₂ - 12 * x) * he
  rw [key, neg_ne_zero]
  exact pow_ne_zero 2 (sub_ne_zero.mpr hX)

end step_function_structure_matrix_step_filtration_foundations

private lemma norm_eds_recurrence_m_plus_minus_2 (hW : elliptic_sequence_property) {R : Type} [CommRing R]
    (b c d : R) (m : ℤ) :
    normEDS b c d (m + 2) * normEDS b c d (m - 2) =
      b ^ 2 * normEDS b c d (m + 1) * normEDS b c d (m - 1) - c * normEDS b c d m ^ 2 := by
  have h := hW R b c d m 2 1
  simp only [IsEllipticNet.rel, add_zero, show (2 : ℤ) + 1 = 3 by norm_num,
    show (2 : ℤ) - 1 = 1 by norm_num, normEDS_one, normEDS_two, normEDS_three] at h
  linear_combination h

public theorem prop_implication_main_theorem : elliptic_sequence_implies_division_polynomial_formula := by
  intro hW K _ W x y h n
  have hS := fun (R : Type) [CommRing R] (b c d : R) (m : ℤ) => norm_eds_recurrence_m_plus_minus_2 hW b c d m
  have he := h.1
  have hδ := prePsi4_eval_formula W x y he
  have h_psi_eval_norm_eds : ∀ m, psi_eval_as_normEDS W x y m = normEDS (2 * y + W.a₁ * x + W.a₃) (W.Ψ₃.eval x)
      (W.Ψ₃.eval x * (6 * x ^ 2 + W.b₂ * x + W.b₄) - (2 * y + W.a₁ * x + W.a₃) ^ 4) m := by
    intro m
    rw [psi_eval_as_normEDS, hδ]
  have h_recurrence : ∀ m, psi_eval_as_normEDS W x y (m + 2) * psi_eval_as_normEDS W x y (m - 2) =
      (2 * y + W.a₁ * x + W.a₃) ^ 2 * psi_eval_as_normEDS W x y (m + 1) * psi_eval_as_normEDS W x y (m - 1) -
        W.Ψ₃.eval x * psi_eval_as_normEDS W x y m ^ 2 := fun m => hS K _ _ _ m
  have cons : ∀ m, psi_eval_as_normEDS W x y (m + 2) * psi_eval_as_normEDS W x y (m - 1) ^ 2 +
      psi_eval_as_normEDS W x y (m - 2) * psi_eval_as_normEDS W x y (m + 1) ^ 2 =
        (6 * x ^ 2 + W.b₂ * x + W.b₄) * psi_eval_as_normEDS W x y (m + 1) * psi_eval_as_normEDS W x y m *
          psi_eval_as_normEDS W x y (m - 1) - (2 * y + W.a₁ * x + W.a₃) ^ 2 * psi_eval_as_normEDS W x y m ^ 3 := by
    intro m
    simp only [h_psi_eval_norm_eds]
    exact normEDS_general_conservation hS _ _ _ m
  have w_odd_symmetry : ∀ m, psi_eval_as_normEDS W x y (-m) = -psi_eval_as_normEDS W x y m := fun m => normEDS_neg ..
  have period_matrix_col0 : psi_eval_as_normEDS W x y 1 = 1 := normEDS_one ..
  have weight_vector_root_height_bounds_3_3 : psi_eval_as_normEDS W x y 3 = W.Ψ₃.eval x := normEDS_three ..
  have derivation_coefficient_uniqueness : weierstrass_sequence_condition (psi_eval_as_normEDS W x y) x (Affine.Point.some x y h) n := by
    by_cases hβ : 2 * y + W.a₁ * x + W.a₃ = 0
    · refine division_polynomial_beta_zero h _ _ _ rfl hβ (nonsingular_psi3_nonzero W x y h hβ) period_matrix_col0 weight_vector_root_height_bounds_3_3 w_odd_symmetry
        (fun m hm => ?_) h_recurrence n
      simp [psi_eval_as_normEDS, normEDS, hm, hβ]
    · exact division_polynomial_beta_nonzero h _ _ _ rfl hβ (beta_squared_expansion W x y he) (psi3_eval_expansion W x)
        (normEDS_zero ..) period_matrix_col0 (normEDS_two ..) weight_vector_root_height_bounds_3_3 w_odd_symmetry h_recurrence cons n
  have hΨ := psiSq_eval_equals_psi_squared W x y he n
  have hΦ := phi_eval_formula W x y he n
  refine ⟨by rw [hΨ, pow_eq_zero_iff two_ne_zero]; exact derivation_coefficient_uniqueness.1, fun kernel_nonzero => ?_⟩
  have hwn : psi_eval_as_normEDS W x y n ≠ 0 := fun h0 => kernel_nonzero (by rw [hΨ, h0]; ring)
  rw [derivation_coefficient_uniqueness.2 hwn, hΦ, hΨ]
  field_simp

public theorem division_polynomial_formula_on_weierstrass_curve_valuation_height_bounds_5_2 : division_polynomial_formula_on_weierstrass_curve_valuation_height_bounds_5_3 :=
  prop_implication_main_theorem opaque_elliptic_sequence_property

end valuation_height_bounds_4
