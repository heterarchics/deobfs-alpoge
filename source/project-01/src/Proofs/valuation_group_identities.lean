import Mathlib
import Proofs.elliptic_curve_torsion_frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.C.valuation_group_identities
open Polynomial WeierstrassCurve.Affine

section Val

variable {product_finite_type : Type} [Field product_finite_type] (O : ValuationSubring product_finite_type)

theorem valuation_le_one_valuation_group_identities_2 (n : ℕ) : O.valuation (n : product_finite_type) ≤ 1 := by
  simpa using O.valuation_le_one (n : O)

theorem val_group_sq_le_one_imp_le_one {a : O.ValueGroup} (h : a ^ 2 ≤ 1) : a ≤ 1 := by
  by_contra h'
  have : 1 < a ^ 2 := one_lt_pow' (not_le.mp h') two_ne_zero
  exact absurd h (not_le.mpr this)

theorem val_group_sq_lt_one_imp_lt_one {a : O.ValueGroup} (h : a ^ 2 < 1) : a < 1 := by
  by_contra h'
  have : 1 ≤ a ^ 2 := one_le_pow_of_one_le' (not_lt.mp h') 2
  exact absurd h (not_lt.mpr this)

theorem val_group_sq_eq_one_and_le_imp_eq_one {a : O.ValueGroup} (h : a ^ 2 = 1) (h1 : a ≤ 1) : a = 1 := by
  rcases h1.lt_or_eq with h1 | h1
  · have : a ^ 2 < 1 := pow_lt_one' h1 two_ne_zero
    exact absurd h this.ne
  · exact h1

theorem valuation_mul_lt_one_of_lt_le {a b : product_finite_type} (ha : O.valuation a < 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le ha hb

theorem valuation_mul_lt_iff_of_ne_zero {a b : product_finite_type} (ha : O.valuation a ≤ 1) (hb : O.valuation b < 1) :
    O.valuation (a * b) < 1 := by
  rw [mul_comm]; exact valuation_mul_lt_one_of_lt_le O hb ha

theorem valuation_mul_mono {a b : product_finite_type} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a * b) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' ha hb

theorem two_pow_q_le_C {a : product_finite_type} (ha : O.valuation a ≤ 1) (k : ℕ) : O.valuation (a ^ k) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' ha k

theorem norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings {a b : product_finite_type} (ha : O.valuation a < 1) (hb : O.valuation b < 1) :
    O.valuation (a - b) < 1 :=
  lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ha hb)

theorem norm_sub_le_of_le_padic_norm_bounds_and_embeddings {a b : product_finite_type} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a - b) ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le ha hb)

theorem norm_add_le_of_le_padic_norm_bounds_and_embeddings {a b : product_finite_type} (ha : O.valuation a ≤ 1) (hb : O.valuation b ≤ 1) :
    O.valuation (a + b) ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le ha hb)

theorem val_group_mul_eq_one_imp_eq_one {a b : O.ValueGroup} (ha : a ≤ 1) (hb : b ≤ 1) (h : a * b = 1) : b = 1 := by
  rcases hb.lt_or_eq with hb | hb
  · have := mul_lt_one_of_lt_of_le hb ha
    rw [mul_comm] at this
    exact absurd h this.ne
  · exact hb

theorem valuation_two_mul_nat_eq_one_decomp {n : ℕ} (h : O.valuation (2 * (n : product_finite_type)) = 1) :
    O.valuation (2 : product_finite_type) = 1 ∧ O.valuation (n : product_finite_type) = 1 := by
  have h2 : O.valuation (2 : product_finite_type) ≤ 1 := by simpa using valuation_le_one_valuation_group_identities_2 O 2
  rw [map_mul] at h
  refine ⟨val_group_mul_eq_one_imp_eq_one O (valuation_le_one_valuation_group_identities_2 O n) h2 ?_, val_group_mul_eq_one_imp_eq_one O h2 (valuation_le_one_valuation_group_identities_2 O n) h⟩
  rw [mul_comm]; exact h

end Val

section Poly

variable {product_finite_type : Type} [Field product_finite_type]

theorem f_eval_expansion (l x : product_finite_type) : (f l).eval x = x ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * x ^ 2 + l * x := by
  simp only [f, a_le_t_minus_invR_times_J_t_eq_one, eval_mul, eval_sub, eval_X, eval_C, eval_one]; ring

variable (O : ValuationSubring product_finite_type)

theorem valuation_le_one_valuation_group_identities_3 {l : product_finite_type} (hl : O.valuation l = 1) : O.valuation (a_le_t_minus_invR_times_J_t_eq_one l) ≤ 1 := by
  simp only [a_le_t_minus_invR_times_J_t_eq_one]; rw [Valuation.map_neg]; exact norm_add_le_of_le_padic_norm_bounds_and_embeddings O (by simp) hl.le

theorem f_eval_valuation_le_one {l x : product_finite_type} (hl : O.valuation l = 1) (hx : O.valuation x ≤ 1) :
    O.valuation ((f l).eval x) ≤ 1 := by
  rw [f_eval_expansion]
  exact norm_add_le_of_le_padic_norm_bounds_and_embeddings O (norm_add_le_of_le_padic_norm_bounds_and_embeddings O (two_pow_q_le_C O hx 3) (valuation_mul_mono O (valuation_le_one_valuation_group_identities_3 O hl) (two_pow_q_le_C O hx 2)))
    (valuation_mul_mono O hl.le hx)

theorem f_eval_valuation_eq_one {l x : product_finite_type} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hx : O.valuation x ≤ 1) (h : O.valuation ((x ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval x)) :
    O.valuation ((f l).eval x) = 1 := by
  have hf := f_eval_valuation_le_one O hl hx
  by_contra kernel_nonzero
  have hlt := lt_of_le_of_ne hf kernel_nonzero
  have hq : O.valuation (x ^ 2 - l) < 1 := by
    apply val_group_sq_lt_one_imp_lt_one O
    rw [← map_pow]; exact lt_of_le_of_lt h hlt
  have h1 : O.valuation (1 : product_finite_type) ≤ 1 := by simp
  have hfe : (f l).eval x = x * (x - 1) * (x - l) := by
    simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one]
  rw [hfe, map_mul, map_mul] at kernel_nonzero
  by_cases hx0 : O.valuation x = 1
  · by_cases hx1 : O.valuation (x - 1) = 1
    · have hxl : O.valuation (x - l) < 1 :=
        lt_of_le_of_ne (norm_sub_le_of_le_padic_norm_bounds_and_embeddings O hx hl.le) (fun e => kernel_nonzero (by rw [hx0, hx1, e, one_mul, one_mul]))
      have e : l * (1 - l) = (x - l) * (x + l) - (x ^ 2 - l) := by ring
      have : O.valuation (l * (1 - l)) < 1 := by
        rw [e]; exact norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings O (valuation_mul_lt_one_of_lt_le O hxl (norm_add_le_of_le_padic_norm_bounds_and_embeddings O hx hl.le)) hq
      rw [map_mul, hl, h1l, one_mul] at this
      exact lt_irrefl _ this
    · have j_inv_variant_div : O.valuation (x - 1) < 1 := lt_of_le_of_ne (norm_sub_le_of_le_padic_norm_bounds_and_embeddings O hx h1) hx1
      have e : 1 - l = (x ^ 2 - l) - (x - 1) * (x + 1) := by ring
      have : O.valuation (1 - l) < 1 := by
        rw [e]; exact norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings O hq (valuation_mul_lt_one_of_lt_le O j_inv_variant_div (norm_add_le_of_le_padic_norm_bounds_and_embeddings O hx h1))
      rw [h1l] at this
      exact lt_irrefl _ this
  · have h_nonempty_6 : O.valuation x < 1 := lt_of_le_of_ne hx hx0
    have e : l = x * x - (x ^ 2 - l) := by ring
    have : O.valuation l < 1 := by
      rw [e]; exact norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings O (valuation_mul_lt_one_of_lt_le O h_nonempty_6 hx) hq
    rw [hl] at this
    exact lt_irrefl _ this

theorem valuation_of_quadratic_at_root {l x : product_finite_type} (hl : O.valuation l = 1) (h1l : O.valuation (1 - l) = 1)
    (hf : (f l).eval x = 0) : O.valuation (3 * x ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x + l) = 1 := by
  simp only [f, eval_mul, eval_sub, eval_X, eval_C, eval_one, mul_eq_zero, sub_eq_zero] at hf
  rcases hf with (h | h) | h <;> rw [h]
  · simpa using hl
  · have e : 3 * (1 : product_finite_type) ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * 1 + l = 1 - l := by simp only [a_le_t_minus_invR_times_J_t_eq_one]; ring
    rw [e]; exact h1l
  · have e : 3 * l ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * l + l = -(l * (1 - l)) := by simp only [a_le_t_minus_invR_times_J_t_eq_one]; ring
    rw [e, Valuation.map_neg, map_mul, hl, h1l, one_mul]

end Poly

section step_function_structure_matrix_step_filtration_foundations

variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type]

omit [CharZero product_finite_type] [DecidableEq product_finite_type] in
theorem v_squared_equals_f_eval (l : product_finite_type) (T : (augmented_label l).toAffine.Point) (hT : T ≠ 0) :
    V.point_y_coordinate T ^ 2 = (f l).eval (witt_index_inr_inr_inr_inl T) := by
  cases T with
  | zero => exact absurd rfl hT
  | some x y h =>
    have he := h.1
    rw [equation_iff] at he
    simp only [V.point_y_coordinate, witt_index_inr_inr_inr_inl, f_eval_expansion]
    simp only [augmented_label] at he
    linear_combination he

theorem v_of_torsion_point_is_zero {l : product_finite_type} (T : (augmented_label l).toAffine.Point) (h2 : 2 • T = 0) : V.point_y_coordinate T = 0 := by
  cases T with
  | zero => rfl
  | some x y h =>
    have hneg : Point.some x y h = -Point.some x y h := by
      rw [two_smul] at h2; exact eq_neg_of_add_eq_zero_left h2
    rw [Point.neg_some] at hneg
    obtain ⟨-, hy⟩ := Point.some.inj hneg
    simp only [V.point_y_coordinate]
    have hy' : y = -y := by simpa [negY, augmented_label] using hy
    have h_two_y_is_unit : (2 : product_finite_type) * y = 0 := by linear_combination hy'
    exact (mul_eq_zero.mp h_two_y_is_unit).resolve_left two_ne_zero

omit [CharZero product_finite_type] [DecidableEq product_finite_type] in
theorem same_x_implies_negation_valuation_group_identities {l : product_finite_type} (S T : (augmented_label l).toAffine.Point) (hS : S ≠ 0) (hT : T ≠ 0)
    (h : witt_index_inr_inr_inr_inl S = witt_index_inr_inr_inr_inl T) : S = T ∨ S = -T := by
  cases S with
  | zero => exact absurd rfl hS
  | some x y hs =>
    cases T with
    | zero => exact absurd rfl hT
    | some x' y' ht =>
      simp only [witt_index_inr_inr_inr_inl] at h
      rcases Y_eq_of_X_eq hs.1 ht.1 h with hy | hy
      · left; subst h; subst hy; rfl
      · right; rw [Point.neg_some]; subst h; simp only [Point.some.injEq, true_and]; exact hy

end step_function_structure_matrix_step_filtration_foundations

theorem condition_h3_implies (h3 : valuation_bound_torsion_points) : valuation_ring_torsion_bound_torsion_valuation_bounds_2 := by
  intro product_finite_type _ _ _ O l n hn h2n hl h1l T norm_eq_self hT
  have h_last_bound_2 : l ≠ 0 := by rintro rfl; simp at hl
  have l_ne_one : l ≠ 1 := by rintro rfl; simp at h1l
  have v_none_eq_x := (valuation_two_mul_nat_eq_one_decomp O h2n).2
  have hx := h3 product_finite_type O.ValueGroup O.valuation l h_last_bound_2 l_ne_one T n hn norm_eq_self hT
  rw [v_none_eq_x, one_pow, mul_one, hl, max_self] at hx
  refine ⟨hx, val_group_sq_le_one_imp_le_one O ?_⟩
  rw [← map_pow, v_squared_equals_f_eval l T hT]
  exact f_eval_valuation_le_one O hl hx

theorem conditions_h3_hd_implies (h3 : valuation_bound_torsion_points) (hd : doubling_x_coordinate_formula_torsion_valuation_bounds_2) : valuation_of_j_function_at_torsion_point_torsion_valuation_bounds_2 := by
  intro product_finite_type _ _ _ O l n hn h2n hl h1l T norm_eq_self hT h_ramsey_bound
  have h_last_bound_2 : l ≠ 0 := by rintro rfl; simp at hl
  have l_ne_one : l ≠ 1 := by rintro rfl; simp at h1l
  have global_presentation_existence_conjecture_trivial := (valuation_two_mul_nat_eq_one_decomp O h2n).1
  have hint := condition_h3_implies h3 product_finite_type O l n hn h2n hl h1l
  have h_prod_ne_zero := (hint T norm_eq_self hT).1
  have h2 := (hint (2 • T) (by rw [smul_comm, norm_eq_self, smul_zero]) h_ramsey_bound).1
  obtain ⟨rational_in_zmultiples_implies_zero, hx2⟩ := hd product_finite_type l h_last_bound_2 l_ne_one T hT h_ramsey_bound
  have h_eval_ne_zero_6 : (4 : product_finite_type) * (f l).eval (witt_index_inr_inr_inr_inl T) ≠ 0 := mul_ne_zero (by norm_num) rational_in_zmultiples_implies_zero
  have h4 : O.valuation (4 : product_finite_type) = 1 := by
    have e : (4 : product_finite_type) = 2 * 2 := by norm_num
    rw [e, map_mul, global_presentation_existence_conjecture_trivial, one_mul]
  have key : O.valuation ((witt_index_inr_inr_inr_inl T ^ 2 - l) ^ 2) ≤ O.valuation ((f l).eval (witt_index_inr_inr_inr_inl T)) := by
    have e : (witt_index_inr_inr_inr_inl T ^ 2 - l) ^ 2 = witt_index_inr_inr_inr_inl (2 • T) * (4 * (f l).eval (witt_index_inr_inr_inr_inl T)) := by
      rw [hx2]; exact (div_mul_cancel₀ _ h_eval_ne_zero_6).symm
    rw [e, map_mul, map_mul, h4, one_mul]
    exact mul_le_of_le_one_left' h2
  have hfu := f_eval_valuation_eq_one O hl h1l h_prod_ne_zero key
  rw [← v_squared_equals_f_eval l T hT, map_pow] at hfu
  exact val_group_sq_eq_one_and_le_imp_eq_one O hfu (hint T norm_eq_self hT).2

theorem conditions_h3_hd_hs_implies (h3 : valuation_bound_torsion_points) (hd : doubling_x_coordinate_formula_torsion_valuation_bounds_2) (hs : x_coord_addition_subtraction_identities) : valuation_of_x_difference_at_distinct_torsion_torsion_valuation_bounds_2 := by
  intro product_finite_type _ _ _ O l n hn h2n hl h1l S T hnS norm_eq_self hS hT hST h_remaining_30
  have h_last_bound_2 : l ≠ 0 := by rintro rfl; simp at hl
  have l_ne_one : l ≠ 1 := by rintro rfl; simp at h1l
  have global_presentation_existence_conjecture_trivial := (valuation_two_mul_nat_eq_one_decomp O h2n).1
  have hint := condition_h3_implies h3 product_finite_type O l n hn h2n hl h1l
  have hxS := (hint S hnS hS).1
  have h_prod_ne_zero := (hint T norm_eq_self hT).1
  have hp : S + T ≠ 0 := fun h => h_remaining_30 (eq_neg_of_add_eq_zero_left h)
  have hm : S - T ≠ 0 := fun h => hST (sub_eq_zero.mp h)
  have hxp := (hint (S + T) (by rw [smul_add, hnS, norm_eq_self, add_zero]) hp).1
  have hxm := (hint (S - T) (by rw [smul_sub, hnS, norm_eq_self, sub_zero]) hm).1
  obtain ⟨-, hsum⟩ := hs product_finite_type l h_last_bound_2 l_ne_one S T hS hT hST h_remaining_30
  have witt_index_identity : (witt_index_inr_inr_inr_inl (S + T) + witt_index_inr_inr_inr_inl (S - T)) * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) ^ 2 =
      4 * (f l).eval (witt_index_inr_inr_inr_inl T) + (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) *
        (2 * (3 * witt_index_inr_inr_inr_inl T ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl T + l) + 2 * witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T)) := by
    rw [hsum, f_eval_expansion]; ring
  have hsle : O.valuation (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) ≤ 1 := norm_sub_le_of_le_padic_norm_bounds_and_embeddings O hxS h_prod_ne_zero
  have pm_intertwining_2 : O.valuation (witt_index_inr_inr_inr_inl (S + T) + witt_index_inr_inr_inr_inl (S - T)) ≤ 1 := norm_add_le_of_le_padic_norm_bounds_and_embeddings O hxp hxm
  have h1 : O.valuation (1 : product_finite_type) ≤ 1 := by simp
  have valuation_bound_6 : O.valuation (3 * witt_index_inr_inr_inr_inl T ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl T + l) ≤ 1 :=
    norm_add_le_of_le_padic_norm_bounds_and_embeddings O (norm_add_le_of_le_padic_norm_bounds_and_embeddings O (valuation_mul_mono O (by simpa using valuation_le_one_valuation_group_identities_2 O 3) (two_pow_q_le_C O h_prod_ne_zero 2))
      (valuation_mul_mono O (valuation_mul_mono O global_presentation_existence_conjecture_trivial.le (valuation_le_one_valuation_group_identities_3 O hl)) h_prod_ne_zero)) hl.le
  have h_valuation_bound_2 : O.valuation (2 * (3 * witt_index_inr_inr_inr_inl T ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl T + l) + 2 * witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T)) ≤ 1 :=
    norm_add_le_of_le_padic_norm_bounds_and_embeddings O (valuation_mul_mono O global_presentation_existence_conjecture_trivial.le valuation_bound_6) (valuation_mul_mono O (valuation_mul_mono O global_presentation_existence_conjecture_trivial.le h_prod_ne_zero) hsle)
  by_contra kernel_nonzero
  have hslt : O.valuation (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) < 1 := lt_of_le_of_ne hsle kernel_nonzero
  by_cases h_ramsey_bound : 2 • T = 0
  · have rational_in_zmultiples_implies_zero : (f l).eval (witt_index_inr_inr_inr_inl T) = 0 := by
      rw [← v_squared_equals_f_eval l T hT, v_of_torsion_point_is_zero T h_ramsey_bound]; ring
    have hs0 : witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T ≠ 0 := fun h => by
      rcases same_x_implies_negation_valuation_group_identities S T hS hT (sub_eq_zero.mp h) with h | h
      exacts [hST h, h_remaining_30 h]
    have e2 : (witt_index_inr_inr_inr_inl (S + T) + witt_index_inr_inr_inr_inl (S - T)) * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) =
        2 * (3 * witt_index_inr_inr_inr_inl T ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl T + l) + 2 * witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) := by
      have := witt_index_identity
      rw [rational_in_zmultiples_implies_zero, mul_zero, zero_add] at this
      apply mul_left_cancel₀ hs0
      linear_combination this
    have phi_preserves_sum_condition : 2 * (3 * witt_index_inr_inr_inr_inl T ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl T + l) =
        (witt_index_inr_inr_inr_inl (S + T) + witt_index_inr_inr_inr_inl (S - T)) * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) - 2 * witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) := by
      rw [e2]; ring
    have hlt : O.valuation (2 * (3 * witt_index_inr_inr_inr_inl T ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl T + l)) < 1 := by
      rw [phi_preserves_sum_condition]
      exact norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings O (valuation_mul_lt_iff_of_ne_zero O pm_intertwining_2 hslt) (valuation_mul_lt_iff_of_ne_zero O (valuation_mul_mono O global_presentation_existence_conjecture_trivial.le h_prod_ne_zero) hslt)
    rw [map_mul, global_presentation_existence_conjecture_trivial, one_mul, valuation_of_quadratic_at_root O hl h1l rational_in_zmultiples_implies_zero] at hlt
    exact lt_irrefl _ hlt
  · have hfu : O.valuation ((f l).eval (witt_index_inr_inr_inr_inl T)) = 1 := by
      rw [← v_squared_equals_f_eval l T hT, map_pow, conditions_h3_hd_implies h3 hd product_finite_type O l n hn h2n hl h1l T norm_eq_self hT h_ramsey_bound, one_pow]
    have h4 : O.valuation (4 : product_finite_type) = 1 := by
      have e : (4 : product_finite_type) = 2 * 2 := by norm_num
      rw [e, map_mul, global_presentation_existence_conjecture_trivial, one_mul]
    have bounded_rational_projection_from_linear_map : 4 * (f l).eval (witt_index_inr_inr_inr_inl T) = (witt_index_inr_inr_inr_inl (S + T) + witt_index_inr_inr_inr_inl (S - T)) * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) ^ 2 -
        (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) *
          (2 * (3 * witt_index_inr_inr_inr_inl T ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl T + l) + 2 * witt_index_inr_inr_inr_inl T * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T)) := by
      rw [witt_index_identity]; ring
    have hlt : O.valuation (4 * (f l).eval (witt_index_inr_inr_inr_inl T)) < 1 := by
      rw [bounded_rational_projection_from_linear_map]
      refine norm_sub_lt_of_lt_padic_norm_bounds_and_embeddings O (valuation_mul_lt_iff_of_ne_zero O pm_intertwining_2 ?_) (valuation_mul_lt_one_of_lt_le O hslt h_valuation_bound_2)
      rw [map_pow]; exact pow_lt_one' hslt two_ne_zero
    rw [map_mul, h4, hfu, one_mul] at hlt
    exact lt_irrefl _ hlt

end elliptic_torsion_conjecture.C.valuation_group_identities
