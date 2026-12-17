import Mathlib
import Proofs.elliptic_curve_torsion_frame
import Proofs.elliptic_curve_x_coord_formulas
import Proofs.adic_valuation_bounds
import Proofs.symmetric_poly_valuation_ineq

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace elliptic_torsion_conjecture.C.valuation_degree_torsion
open Polynomial WeierstrassCurve.Affine


variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type]

theorem with_top_int_cases (a : WithTop ℤ) : a = ⊤ ∨ ∃ n : ℤ, a = (n : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem nonneg_with_top_int_sum_zero {a b c : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 := by
  rcases with_top_int_cases a with rfl | ⟨a, rfl⟩
  · simp at h
  rcases with_top_int_cases b with rfl | ⟨b, rfl⟩
  · simp at h
  rcases with_top_int_cases c with rfl | ⟨c, rfl⟩
  · simp at h
  have h' : a + b + c = 0 := by exact_mod_cast h
  have ha' : 0 ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast hb
  have hc' : 0 ≤ c := by exact_mod_cast hc
  constructor
  · have : a = 0 := by omega
    simp [this]
  · have : b = 0 := by omega
    simp [this]

theorem add_valuation_nat_nonneg_valuation_degree_torsion (w : AddValuation product_finite_type (WithTop ℤ)) (n : ℕ) : 0 ≤ w (n : product_finite_type) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact AddValuation.map_le_add w ih (by simp)

theorem x_coord_neg_eq {l : product_finite_type} (P : (augmented_label l).toAffine.Point) : witt_index_inr_inr_inr_inl (-P) = witt_index_inr_inr_inr_inl P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem degree_zero_eq_zero {l : product_finite_type} : witt_index_inr_inr_inr_inl (0 : (augmented_label l).toAffine.Point) = 0 := rfl

theorem degree_zero_implies_special_point {l : product_finite_type} (hl : l ≠ 0) (P : (augmented_label l).toAffine.Point) (hP : P ≠ 0)
    (hx : witt_index_inr_inr_inr_inl P = 0) : P = origin_point l hl := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    simp only [witt_index_inr_inr_inr_inl] at hx
    subst hx
    have heq := h.1
    rw [equation_iff] at heq
    simp [augmented_label] at heq
    subst heq
    rfl

theorem negation_is_self {l : product_finite_type} (hl : l ≠ 0) : -(origin_point l hl) = origin_point l hl := by
  unfold origin_point
  rw [Point.neg_some]
  simp [negY, augmented_label]

theorem two_smul_zero {l : product_finite_type} (hl : l ≠ 0) : 2 • (origin_point l hl) = 0 := by
  calc 2 • (origin_point l hl) = origin_point l hl + origin_point l hl := two_nsmul _
    _ = origin_point l hl + -(origin_point l hl) := by rw [negation_is_self]
    _ = 0 := add_neg_cancel _

theorem special_point_degree_zero {l : product_finite_type} (hl : l ≠ 0) : witt_index_inr_inr_inr_inl (origin_point l hl) = 0 := rfl

theorem val_zero_is_zero_valuation_transfer_and_valuation_properties (valuation_bound_4 : valuation_bound_torsion_points) {l : product_finite_type} (hl : l ≠ 0) (l_ne_one : l ≠ 1) (w : AddValuation product_finite_type (WithTop ℤ))
    (hwl : 0 < w l) (n : ℕ) (hn : 0 < n) (hwn : w (n : product_finite_type) = 0)
    (T : (augmented_label l).toAffine.Point) (hT : n • T = 0) (valuation_subring_integral : T ≠ 0) : 0 ≤ w (witt_index_inr_inr_inr_inl T) := by
  have h := valuation_bound_4 product_finite_type (Multiplicative (WithTop ℤ)ᵒᵈ) (AddValuation.toValuation w) l hl l_ne_one T n hn hT valuation_subring_integral
  have e1 : ∀ x, AddValuation.toValuation w x = Multiplicative.ofAdd (OrderDual.toDual (w x)) :=
    fun x => rfl
  rw [e1, e1, e1, hwn] at h
  have h1 : Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) = 1 := rfl
  rw [h1, one_pow, mul_one] at h
  have h2 : Multiplicative.ofAdd (OrderDual.toDual (w l)) ≤ 1 := by
    rw [← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]
    exact hwl.le
  rw [max_eq_left h2, ← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual] at h
  exact h

theorem with_top_int_add_le_add {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ X + Y := by
  rw [WithTop.coe_add]; exact add_le_add h1 h2

theorem int_lt_withtop_succ_le {t : ℤ} {X : WithTop ℤ} (h : (t : WithTop ℤ) < X) : ((t + 1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases with_top_int_cases X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have : t < m := by exact_mod_cast h
    exact_mod_cast (by omega : t + 1 ≤ m)

theorem with_top_int_nonneg_ne_zero_implies_one_le {X : WithTop ℤ} (h0 : 0 ≤ X) (h1 : X ≠ 0) : ((1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases with_top_int_cases X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have a : 0 ≤ m := by exact_mod_cast h0
    have b : m ≠ 0 := fun h => h1 (by rw [h]; rfl)
    exact_mod_cast (by omega : 1 ≤ m)

theorem with_top_int_sum_eq_implies_eq {t : ℤ} {X Y : WithTop ℤ} (h1 : (t : WithTop ℤ) ≤ X) (h2 : (t : WithTop ℤ) ≤ Y)
    (h : X + Y = ((2 * t : ℤ) : WithTop ℤ)) : X = t := by
  rcases with_top_int_cases X with rfl | ⟨a, rfl⟩
  · exact absurd (h.symm.trans (top_add Y)) WithTop.coe_ne_top
  rcases with_top_int_cases Y with rfl | ⟨b, rfl⟩
  · exact absurd (h.symm.trans (add_top _)) WithTop.coe_ne_top
  have h' : a + b = 2 * t := by exact_mod_cast h
  have h_coeff_eq_13 : t ≤ a := by exact_mod_cast h1
  have h2' : t ≤ b := by exact_mod_cast h2
  have : a = t := by omega
  rw [this]

structure torsion_valuation_setup (l : product_finite_type) (w : AddValuation product_finite_type (WithTop ℤ)) (n : ℕ) : Prop where
  hl : l ≠ 0
  l_ne_one : l ≠ 1
  valuation_bound_4 : valuation_bound_torsion_points
  hwl : 0 < w l
  hn : 0 < n
  hwn : w (n : product_finite_type) = 0
  exists_lift_with_decomposition : w (2 : product_finite_type) = 0
  he0 : n • origin_point l hl = 0

section Main
variable {l : product_finite_type} {w : AddValuation product_finite_type (WithTop ℤ)} {n : ℕ}

theorem torsion_valuation_setup.nonneg_s (hS : torsion_valuation_setup l w n) {P : (augmented_label l).toAffine.Point} (hP : n • P = 0)
    (hP0 : P ≠ 0) : 0 ≤ w (witt_index_inr_inr_inr_inl P) :=
  val_zero_is_zero_valuation_transfer_and_valuation_properties hS.valuation_bound_4 hS.hl hS.l_ne_one w hS.hwl n hS.hn hS.hwn P hP hP0

theorem torsion_valuation_setup.fourth_moment_residual (hS : torsion_valuation_setup l w n) : w (4 : product_finite_type) = 0 := by
  have : (4 : product_finite_type) = 2 * 2 := by norm_num
  rw [this, AddValuation.map_mul, hS.exists_lift_with_decomposition, add_zero]

theorem torsion_valuation_setup.torsion_setup_w_discriminant_eq_zero (hS : torsion_valuation_setup l w n) : w (a_le_t_minus_invR_times_J_t_eq_one l) = 0 := by
  have h : w (1 + l) = 0 := by
    rw [AddValuation.map_add_eq_of_lt_left w (by rw [AddValuation.map_one]; exact hS.hwl),
      AddValuation.map_one]
  rw [a_le_t_minus_invR_times_J_t_eq_one, AddValuation.map_neg, h]

theorem valuation_sub_eq_when_smaller_valuation_degree_torsion {x : product_finite_type} (hx : w x < w l) : w (x - l) = w x := by
  rw [sub_eq_add_neg]
  exact AddValuation.map_add_eq_of_lt_left w (by rwa [AddValuation.map_neg])

theorem torsion_valuation_setup.torsion_setup_finite_val_implies_nonzero (hS : torsion_valuation_setup l w n) {P : (augmented_label l).toAffine.Point} {t : ℤ}
    (h : w (witt_index_inr_inr_inr_inl P) = (t : WithTop ℤ)) : P ≠ 0 := by
  rintro rfl
  rw [degree_zero_eq_zero, AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

theorem sum_diff_valuation_zero_for_distinct_torsion (hS : torsion_valuation_setup l w n) {P Q : (augmented_label l).toAffine.Point} (hP : n • P = 0)
    (hQ : n • Q = 0) (hP0 : P ≠ 0) (h_log_height_nonneg_2 : Q ≠ 0) (hwP : w (witt_index_inr_inr_inr_inl P) = 0) (aeval_x_in_q : w (witt_index_inr_inr_inr_inl Q) = 0)
    (hPQ : P ≠ Q) (h_p_ne_neg_q : P ≠ -Q) : w (witt_index_inr_inr_inr_inl (P + Q)) = 0 ∧ w (witt_index_inr_inr_inr_inl (P - Q)) = 0 := by
  have h := (x_coordinate_addition_subtraction_identities product_finite_type l hS.hl hS.l_ne_one P Q hP0 h_log_height_nonneg_2 hPQ h_p_ne_neg_q).1
  have hs : 0 ≤ w (witt_index_inr_inr_inr_inl P - witt_index_inr_inr_inr_inl Q) := AddValuation.map_le_sub w (by rw [hwP]) (by rw [aeval_x_in_q])
  have hpq : w (witt_index_inr_inr_inr_inl P * witt_index_inr_inr_inr_inl Q) = 0 := by rw [AddValuation.map_mul, hwP, aeval_x_in_q, add_zero]
  have hr : w (witt_index_inr_inr_inr_inl P * witt_index_inr_inr_inr_inl Q - l) = 0 := by
    rw [valuation_sub_eq_when_smaller_valuation_degree_torsion (by rw [hpq]; exact hS.hwl), hpq]
  have h2 := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hr,
    smul_zero] at h2
  have hA : P + Q ≠ 0 := fun h0 => h_p_ne_neg_q (eq_neg_of_add_eq_zero_left h0)
  have hB : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  exact nonneg_with_top_int_sum_zero (hS.nonneg_s (by rw [nsmul_add, hP, hQ, add_zero]) hA)
    (hS.nonneg_s (by rw [nsmul_sub, hP, hQ, sub_zero]) hB) (nsmul_nonneg hs 2) h2

theorem double_valuation_zero (hS : torsion_valuation_setup l w n) {P : (augmented_label l).toAffine.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (two_p_ne_zero : 2 • P ≠ 0) (hwP : w (witt_index_inr_inr_inr_inl P) = 0) : w (witt_index_inr_inr_inr_inl (2 • P)) = 0 := by
  obtain ⟨hf, hx⟩ := doubling_x_coordinate_formula_torsion_valuation_bounds_3 product_finite_type l hS.hl hS.l_ne_one P hP0 two_p_ne_zero
  have hfe : (f l).eval (witt_index_inr_inr_inr_inl P) = witt_index_inr_inr_inr_inl P * (witt_index_inr_inr_inr_inl P - 1) * (witt_index_inr_inr_inr_inl P - l) := by simp [f]
  have h4 : (4 : product_finite_type) * (f l).eval (witt_index_inr_inr_inr_inl P) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hx2 : witt_index_inr_inr_inr_inl (2 • P) * (4 * (f l).eval (witt_index_inr_inr_inr_inl P)) = (witt_index_inr_inr_inr_inl P ^ 2 - l) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ h4]
  have hpq : w (witt_index_inr_inr_inr_inl P ^ 2) = 0 := by rw [AddValuation.map_pow, hwP, smul_zero]
  have hr : w (witt_index_inr_inr_inr_inl P ^ 2 - l) = 0 := by rw [valuation_sub_eq_when_smaller_valuation_degree_torsion (by rw [hpq]; exact hS.hwl), hpq]
  have hxl : w (witt_index_inr_inr_inr_inl P - l) = 0 := by rw [valuation_sub_eq_when_smaller_valuation_degree_torsion (by rw [hwP]; exact hS.hwl), hwP]
  have hx1 : 0 ≤ w (witt_index_inr_inr_inr_inl P - 1) :=
    AddValuation.map_le_sub w (by rw [hwP]) (by rw [AddValuation.map_one])
  have bilinear_form_neg_left : 0 ≤ w (4 * (f l).eval (witt_index_inr_inr_inr_inl P)) := by
    rw [hfe, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.fourth_moment_residual, hwP, hxl]
    simpa using hx1
  have h2 := congrArg w hx2
  rw [AddValuation.map_mul, AddValuation.map_pow, hr, smul_zero] at h2
  have h3 : w (witt_index_inr_inr_inr_inl (2 • P)) + w (4 * (f l).eval (witt_index_inr_inr_inr_inl P)) + 0 = 0 := by rw [add_zero]; exact h2
  exact (nonneg_with_top_int_sum_zero (hS.nonneg_s (by rw [smul_comm, hP, smul_zero]) two_p_ne_zero) bilinear_form_neg_left le_rfl h3).1

def coordinate_image_set (n : ℕ) (w : AddValuation product_finite_type (WithTop ℤ)) (P : (augmented_label l).toAffine.Point) : Prop :=
  n • P = 0 ∧ (P = 0 ∨ w (witt_index_inr_inr_inr_inl P) = 0)

theorem torsion_valuation_condition_neg {P : (augmented_label l).toAffine.Point} (hP : coordinate_image_set n w P) : coordinate_image_set n w (-P) :=
  ⟨by rw [smul_neg, hP.1, neg_zero],
    hP.2.imp (fun h => by rw [h, neg_zero]) (fun h => by rw [x_coord_neg_eq]; exact h)⟩

theorem torsion_valuation_condition_add (hS : torsion_valuation_setup l w n) {P Q : (augmented_label l).toAffine.Point} (hP : coordinate_image_set n w P)
    (hQ : coordinate_image_set n w Q) : coordinate_image_set n w (P + Q) := by
  refine ⟨by rw [nsmul_add, hP.1, hQ.1, add_zero], ?_⟩
  by_cases hs : P + Q = 0
  · exact Or.inl hs
  right
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add]; exact hQ.2.resolve_left (by rintro rfl; exact hs (add_zero _))
  by_cases h_log_height_nonneg_2 : Q = 0
  · subst h_log_height_nonneg_2; rw [add_zero]; exact hP.2.resolve_left hP0
  have hwP := hP.2.resolve_left hP0
  have aeval_x_in_q := hQ.2.resolve_left h_log_height_nonneg_2
  by_cases hPQ : P = Q
  · subst hPQ
    rw [← two_nsmul]
    exact double_valuation_zero hS hP.1 hP0 (by rwa [two_nsmul]) hwP
  · exact (sum_diff_valuation_zero_for_distinct_torsion hS hP.1 hQ.1 hP0 h_log_height_nonneg_2 hwP aeval_x_in_q hPQ
      (fun h => hs (by rw [h, neg_add_cancel]))).1

def valuation_etale_compatibility (hS : torsion_valuation_setup l w n) (C : AddSubgroup (augmented_label l).toAffine.Point) (hC : ∀ T ∈ C, n • T = 0) :
    AddSubgroup (augmented_label l).toAffine.Point where
  carrier := {T | T ∈ C ∧ (T = 0 ∨ w (witt_index_inr_inr_inr_inl T) = 0)}
  zero_mem' := ⟨C.zero_mem, Or.inl rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨C.add_mem ha.1 hb.1, (torsion_valuation_condition_add hS ⟨hC a ha.1, ha.2⟩ ⟨hC b hb.1, hb.2⟩).2⟩
  neg_mem' := fun {a} ha => ⟨C.neg_mem ha.1, (torsion_valuation_condition_neg ⟨hC a ha.1, ha.2⟩).2⟩

theorem subgroup_with_vanishing_valuation_mem_iff (hS : torsion_valuation_setup l w n) (C : AddSubgroup (augmented_label l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) (T : (augmented_label l).toAffine.Point) :
    T ∈ valuation_etale_compatibility hS C hC ↔ T ∈ C ∧ (T = 0 ∨ w (witt_index_inr_inr_inr_inl T) = 0) := Iff.rfl

theorem valuation_bound_implies_valuation_degree_torsion (hS : torsion_valuation_setup l w n) {T : (augmented_label l).toAffine.Point} (hT : n • T = 0) (valuation_subring_integral : T ≠ 0)
    (height_bound_witness : w l ≤ w (witt_index_inr_inr_inr_inl T)) : coordinate_image_set n w (T + origin_point l hS.hl) := by
  have h_g_d_c : n • (T + origin_point l hS.hl) = 0 := by rw [nsmul_add, hT, hS.he0, add_zero]
  refine ⟨h_g_d_c, ?_⟩
  by_cases he : T = origin_point l hS.hl
  · left; rw [he, ← two_nsmul, two_smul_zero]
  right
  have hx0 : witt_index_inr_inr_inr_inl T ≠ 0 := fun h => he (degree_zero_implies_special_point hS.hl T valuation_subring_integral h)
  have kernel_nonzero : T + origin_point l hS.hl ≠ 0 := by
    intro h; apply he; rw [← negation_is_self hS.hl]; exact eq_neg_of_add_eq_zero_left h
  have h1 := hS.nonneg_s h_g_d_c kernel_nonzero
  rw [two_torsion_translation_formula_torsion_valuation_bounds_3 product_finite_type l hS.hl hS.l_ne_one T valuation_subring_integral he] at h1 ⊢
  rw [AddValuation.map_div] at h1 ⊢
  have h_prod_ne_zero : w (witt_index_inr_inr_inr_inl T) ≠ ⊤ := by rwa [ne_eq, AddValuation.top_iff]
  have h_u_exists : w l ≠ ⊤ := by rw [ne_eq, AddValuation.top_iff]; exact hS.hl
  rcases with_top_int_cases (w l) with h | ⟨a, ha⟩
  · exact absurd h h_u_exists
  rcases with_top_int_cases (w (witt_index_inr_inr_inr_inl T)) with h | ⟨b, hb⟩
  · exact absurd h h_prod_ne_zero
  rw [ha, hb] at h1 height_bound_witness ⊢
  have hsub : ((a : WithTop ℤ) - (b : WithTop ℤ)) = ((a - b : ℤ) : WithTop ℤ) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [hsub] at h1 ⊢
  have h_coeff_eq_13 : 0 ≤ a - b := by exact_mod_cast h1
  have h2' : a ≤ b := by exact_mod_cast height_bound_witness
  have : a - b = 0 := by omega
  rw [this]; rfl

theorem difference_in_subgroup_under_valuation_bound (hS : torsion_valuation_setup l w n) (C : AddSubgroup (augmented_label l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {T T' : (augmented_label l).toAffine.Point} (hT : T ∈ C) (hT' : T' ∈ C)
    (valuation_subring_integral : T ≠ 0) (h_prod_measure : T' ≠ 0) (hw : w l ≤ w (witt_index_inr_inr_inr_inl T)) (hw' : w l ≤ w (witt_index_inr_inr_inr_inl T')) :
    T - T' ∈ valuation_etale_compatibility hS C hC := by
  have hu := torsion_valuation_condition_add hS (valuation_bound_implies_valuation_degree_torsion hS (hC T hT) valuation_subring_integral hw) (torsion_valuation_condition_neg (valuation_bound_implies_valuation_degree_torsion hS (hC T' hT') h_prod_measure hw'))
  have he : T + origin_point l hS.hl + -(T' + origin_point l hS.hl) = T - T' := by abel
  rw [he] at hu
  exact ⟨C.sub_mem hT hT', hu.2⟩

theorem equal_valuation_sum_or_diff_in_subgroup (hS : torsion_valuation_setup l w n) (C : AddSubgroup (augmented_label l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {S T : (augmented_label l).toAffine.Point} (hSC : S ∈ C) (h_analyticity_3 : T ∈ C) (t : ℤ)
    (height_of_finite_family_nonneg : 0 < t) (main_result_with_hypotheses_padic_matrix_lie_algebra : (t : WithTop ℤ) < w l) (w_in_s : w (witt_index_inr_inr_inr_inl S) = t) (h_w_mem_t : w (witt_index_inr_inr_inr_inl T) = t) :
    S - T ∈ valuation_etale_compatibility hS C hC ∨ S + T ∈ valuation_etale_compatibility hS C hC := by
  by_cases h1 : S = T
  · left; rw [h1, sub_self]; exact (valuation_etale_compatibility hS C hC).zero_mem
  by_cases h2 : S = -T
  · right; rw [h2, neg_add_cancel]; exact (valuation_etale_compatibility hS C hC).zero_mem
  have hS0 : S ≠ 0 := hS.torsion_setup_finite_val_implies_nonzero w_in_s
  have valuation_subring_integral : T ≠ 0 := hS.torsion_setup_finite_val_implies_nonzero h_w_mem_t
  have h := (x_coordinate_addition_subtraction_identities product_finite_type l hS.hl hS.l_ne_one S T hS0 valuation_subring_integral h1 h2).2
  have hb : w (4 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T) = ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.fourth_moment_residual, hS.torsion_setup_w_discriminant_eq_zero, w_in_s, h_w_mem_t,
      zero_add, zero_add, ← WithTop.coe_add]
    congr 1; ring
  have e1 : (t : WithTop ℤ) ≤ w (witt_index_inr_inr_inr_inl S + witt_index_inr_inr_inr_inl T) := AddValuation.map_le_add w w_in_s.ge h_w_mem_t.ge
  have e2 : ((t + 1 : ℤ) : WithTop ℤ) ≤ w (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T + l) := by
    apply AddValuation.map_le_add w
    · rw [AddValuation.map_mul, w_in_s, h_w_mem_t, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · exact int_lt_withtop_succ_le main_result_with_hypotheses_padic_matrix_lie_algebra
  have ha : ((2 * t + 1 : ℤ) : WithTop ℤ) ≤ w (2 * (witt_index_inr_inr_inr_inl S + witt_index_inr_inr_inr_inl T) * (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T + l)) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, hS.exists_lift_with_decomposition, zero_add]
    calc ((2 * t + 1 : ℤ) : WithTop ℤ) = ((t + (t + 1) : ℤ) : WithTop ℤ) := by congr 1; ring
      _ ≤ _ := with_top_int_add_le_add e1 e2
  have hR : w (2 * (witt_index_inr_inr_inr_inl S + witt_index_inr_inr_inr_inl T) * (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T + l) + 4 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T) =
      ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_add_eq_of_lt_right w (by
      rw [hb]; exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * t < 2 * t + 1)) ha), hb]
  rw [← h, AddValuation.map_mul, AddValuation.map_pow] at hR
  have hs : (t : WithTop ℤ) ≤ w (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) := AddValuation.map_le_sub w w_in_s.ge h_w_mem_t.ge
  have hA : S + T ≠ 0 := fun h0 => h2 (eq_neg_of_add_eq_zero_left h0)
  have hB : S - T ≠ 0 := sub_ne_zero.mpr h1
  by_contra hcon
  rw [not_or] at hcon
  have hp : ((1 : ℤ) : WithTop ℤ) ≤ w (witt_index_inr_inr_inr_inl (S + T)) :=
    with_top_int_nonneg_ne_zero_implies_one_le (hS.nonneg_s (by rw [nsmul_add, hC S hSC, hC T h_analyticity_3, add_zero]) hA)
      (fun h0 => hcon.2 ⟨C.add_mem hSC h_analyticity_3, Or.inr h0⟩)
  have hm : ((1 : ℤ) : WithTop ℤ) ≤ w (witt_index_inr_inr_inr_inl (S - T)) :=
    with_top_int_nonneg_ne_zero_implies_one_le (hS.nonneg_s (by rw [nsmul_sub, hC S hSC, hC T h_analyticity_3, sub_zero]) hB)
      (fun h0 => hcon.1 ⟨C.sub_mem hSC h_analyticity_3, Or.inr h0⟩)
  have hsum : ((1 : ℤ) : WithTop ℤ) ≤ w (witt_index_inr_inr_inr_inl (S + T) + witt_index_inr_inr_inr_inl (S - T)) := AddValuation.map_le_add w hp hm
  have h2s : ((t + t : ℤ) : WithTop ℤ) ≤ 2 • w (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) := by
    rw [two_nsmul]; exact with_top_int_add_le_add hs hs
  have := with_top_int_add_le_add hsum h2s
  rw [hR] at this
  have : 1 + (t + t) ≤ 2 * t := by exact_mod_cast this
  omega

theorem valuation_sum_identity_valuation_degree_torsion (hS : torsion_valuation_setup l w n) {T1 S : (augmented_label l).toAffine.Point} (hS0 : S ≠ 0)
    (w_in_s : w (witt_index_inr_inr_inr_inl S) = 0) (t1 : ℤ) (height_of_finite_family_nonneg : 0 < t1) (main_result_with_hypotheses_padic_matrix_lie_algebra : (t1 : WithTop ℤ) < w l)
    (h_w_mem_t : w (witt_index_inr_inr_inr_inl T1) = t1) :
    w (witt_index_inr_inr_inr_inl (T1 + S)) + w (witt_index_inr_inr_inr_inl (T1 - S)) = ((2 * t1 : ℤ) : WithTop ℤ) := by
  have valuation_subring_integral : T1 ≠ 0 := hS.torsion_setup_finite_val_implies_nonzero h_w_mem_t
  have kernel_nonzero : t1 ≠ 0 := by omega
  have h1 : T1 ≠ S := by
    rintro rfl; rw [w_in_s] at h_w_mem_t; exact kernel_nonzero (by exact_mod_cast h_w_mem_t.symm)
  have h2 : T1 ≠ -S := by
    rintro rfl; rw [x_coord_neg_eq, w_in_s] at h_w_mem_t; exact kernel_nonzero (by exact_mod_cast h_w_mem_t.symm)
  have h := (x_coordinate_addition_subtraction_identities product_finite_type l hS.hl hS.l_ne_one T1 S valuation_subring_integral hS0 h1 h2).1
  have hd : w (witt_index_inr_inr_inr_inl T1 - witt_index_inr_inr_inr_inl S) = 0 := by
    rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_right w (by
      rw [AddValuation.map_neg, w_in_s, h_w_mem_t]; exact_mod_cast height_of_finite_family_nonneg), AddValuation.map_neg, w_in_s]
  have hp : w (witt_index_inr_inr_inr_inl T1 * witt_index_inr_inr_inr_inl S) = t1 := by rw [AddValuation.map_mul, h_w_mem_t, w_in_s, add_zero]
  have hr : w (witt_index_inr_inr_inr_inl T1 * witt_index_inr_inr_inr_inl S - l) = t1 := by rw [valuation_sub_eq_when_smaller_valuation_degree_torsion (by rw [hp]; exact main_result_with_hypotheses_padic_matrix_lie_algebra), hp]
  have h2' := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hd, hr,
    smul_zero, add_zero] at h2'
  rw [h2', two_nsmul, ← WithTop.coe_add]; congr 1; ring

theorem valuation_preserved_by_subgroup_addition (hS : torsion_valuation_setup l w n) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) {T : (augmented_label l).toAffine.Point} (h_analyticity_3 : T ∈ C) (t : ℤ) (height_of_finite_family_nonneg : 0 < t)
    (main_result_with_hypotheses_padic_matrix_lie_algebra : (t : WithTop ℤ) < w l) (h_w_mem_t : w (witt_index_inr_inr_inr_inl T) = t) {S' : (augmented_label l).toAffine.Point}
    (hS' : S' ∈ valuation_etale_compatibility hS C hC) : w (witt_index_inr_inr_inr_inl (T + S')) = t := by
  have hfin : (valuation_etale_compatibility hS C hC : Set (augmented_label l).toAffine.Point).Finite :=
    (Set.toFinite (C : Set (augmented_label l).toAffine.Point)).subset (fun x hx => hx.1)
  obtain ⟨S1, hS1, exists_orthogonal_nilpotent_element⟩ := Set.exists_min_image _ (fun S => w (witt_index_inr_inr_inr_inl (T + S))) hfin
    ⟨0, (valuation_etale_compatibility hS C hC).zero_mem⟩
  have sum_in_cone : T + S1 ∈ C := C.add_mem h_analyticity_3 hS1.1
  have hle : w (witt_index_inr_inr_inr_inl (T + S1)) ≤ t := by
    have := exists_orthogonal_nilpotent_element 0 (valuation_etale_compatibility hS C hC).zero_mem; rwa [add_zero, h_w_mem_t] at this
  have t_s1_not_in : T + S1 ∉ valuation_etale_compatibility hS C hC := by
    intro h
    have h' : T ∈ valuation_etale_compatibility hS C hC := by
      have := (valuation_etale_compatibility hS C hC).sub_mem h hS1; rwa [add_sub_cancel_right] at this
    rcases h'.2 with h0 | h0
    · exact hS.torsion_setup_finite_val_implies_nonzero h_w_mem_t h0
    · rw [h_w_mem_t] at h0; exact (by omega : t ≠ 0) (by exact_mod_cast h0)
  have t_plus_s1_ne : T + S1 ≠ 0 := fun h => t_s1_not_in (h ▸ (valuation_etale_compatibility hS C hC).zero_mem)
  have hnn : 0 ≤ w (witt_index_inr_inr_inr_inl (T + S1)) := hS.nonneg_s (hC _ sum_in_cone) t_plus_s1_ne
  have kernel_nonzero : w (witt_index_inr_inr_inr_inl (T + S1)) ≠ 0 := fun h => t_s1_not_in ⟨sum_in_cone, Or.inr h⟩
  rcases with_top_int_cases (w (witt_index_inr_inr_inr_inl (T + S1))) with h | ⟨t1, flat_subproperty_from_valuation_separation⟩
  · rw [h] at hle; exact absurd hle (by simp)
  rw [flat_subproperty_from_valuation_separation] at hle hnn kernel_nonzero
  have h_t1_le_t : t1 ≤ t := by exact_mod_cast hle
  have h_t1_pos : 0 < t1 := by
    have a : 0 ≤ t1 := by exact_mod_cast hnn
    have b : t1 ≠ 0 := fun h => kernel_nonzero (by rw [h]; rfl)
    omega
  have t1_lt_w_l : (t1 : WithTop ℤ) < w l := lt_of_le_of_lt hle main_result_with_hypotheses_padic_matrix_lie_algebra
  have key : ∀ S ∈ valuation_etale_compatibility hS C hC, w (witt_index_inr_inr_inr_inl (T + S1 + S)) = t1 := by
    intro S local_smoothness
    by_cases hS0 : S = 0
    · rw [hS0, add_zero, flat_subproperty_from_valuation_separation]
    have hp := valuation_sum_identity_valuation_degree_torsion hS hS0 (local_smoothness.2.resolve_left hS0) t1 h_t1_pos t1_lt_w_l flat_subproperty_from_valuation_separation
    have a1 : w (witt_index_inr_inr_inr_inl (T + S1)) ≤ w (witt_index_inr_inr_inr_inl (T + S1 + S)) := by
      have := exists_orthogonal_nilpotent_element (S1 + S) ((valuation_etale_compatibility hS C hC).add_mem hS1 local_smoothness); rwa [← add_assoc] at this
    have a2 : w (witt_index_inr_inr_inr_inl (T + S1)) ≤ w (witt_index_inr_inr_inr_inl (T + S1 - S)) := by
      have := exists_orthogonal_nilpotent_element (S1 - S) ((valuation_etale_compatibility hS C hC).sub_mem hS1 local_smoothness); rwa [← add_sub_assoc] at this
    rw [flat_subproperty_from_valuation_separation] at a1 a2
    exact with_top_int_sum_eq_implies_eq a1 a2 hp
  have h_tendsto_3 : w (witt_index_inr_inr_inr_inl T) = t1 := by
    have := key (-S1) ((valuation_etale_compatibility hS C hC).neg_mem hS1); rwa [add_neg_cancel_right] at this
  have := key (S' - S1) ((valuation_etale_compatibility hS C hC).sub_mem hS' hS1)
  rw [show T + S1 + (S' - S1) = T + S' by abel] at this
  rw [this]; rw [h_w_mem_t] at h_tendsto_3; exact h_tendsto_3.symm

end Main

section Count
variable {l : product_finite_type} {w : AddValuation product_finite_type (WithTop ℤ)}

def val (w : AddValuation product_finite_type (WithTop ℤ)) (T : (augmented_label l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (witt_index_inr_inr_inr_inl T))

theorem untop_d_roundtrip {X : WithTop ℤ} (h : X ≠ ⊤) : ((WithTop.untopD 0 X : ℤ) : WithTop ℤ) = X := by
  rcases with_top_int_cases X with rfl | ⟨m, rfl⟩
  · exact absurd rfl h
  · rw [WithTop.untopD_coe]

theorem with_top_le_conjunction_simplify (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X ≤ ((t - 1 : ℤ) : WithTop ℤ) := by
  rcases with_top_int_cases X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

theorem with_top_eq_iff_le_and_not_le (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ ¬ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X = (t : WithTop ℤ) := by
  rcases with_top_int_cases X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_eq_coe]; omega

theorem valuation_sum_decomposition_valuation_degree_torsion (algebraic_element : Finset (augmented_label l).toAffine.Point) (t : ℤ) :
    ∑ T ∈ algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) ≤ (t : WithTop ℤ)), val w T =
      ∑ T ∈ algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), val w T +
        ((algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) = (t : WithTop ℤ))).card : ℤ) * t := by
  rw [← Finset.sum_filter_add_sum_filter_not (algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) ≤ (t : WithTop ℤ)))
    (fun T => w (witt_index_inr_inr_inr_inl T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), Finset.filter_filter, Finset.filter_filter]
  rw [Finset.filter_congr (fun T _ => with_top_le_conjunction_simplify (w (witt_index_inr_inr_inr_inl T)) t),
    Finset.filter_congr (fun T _ => with_top_eq_iff_le_and_not_le (w (witt_index_inr_inr_inr_inl T)) t)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => t), Finset.sum_const, nsmul_eq_mul]
  intro T hT
  rw [val, (Finset.mem_filter.1 hT).2, WithTop.untopD_coe]

theorem esymm_in_subfield (K0 : Subfield product_finite_type) (s : Multiset product_finite_type)
    (h : ∀ i, ((s.map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (m : ℕ)
    (hm : m ≤ Multiset.card s) : s.esymm m ∈ K0 := by
  have h1 := Multiset.prod_X_sub_C_coeff s (k := Multiset.card s - m) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hm] at h1
  have h2 : s.esymm m = (-1) ^ m *
      ((s.map fun x => X - Polynomial.C x).prod).coeff (Multiset.card s - m) := by
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [h2]
  exact K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) _) (h _)

theorem polynomial_product_from_coset_rep (C : AddSubgroup (augmented_label l).toAffine.Point) (algebraic_element : Finset (augmented_label l).toAffine.Point)
    (hCs : (algebraic_element : Set (augmented_label l).toAffine.Point) = nonzero_points_set l C) :
    dense_predicate l C = ((algebraic_element.val.map witt_index_inr_inr_inr_inl).map fun x => X - Polynomial.C x).prod := by
  rw [dense_predicate, ← hCs, finprod_mem_coe_finset, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

theorem valuation_sum_divisibility (K0 : Subfield product_finite_type) (e : ℕ)
    (hK : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (algebraic_element : Finset (augmented_label l).toAffine.Point)
    (h_deg : ∀ i, (((algebraic_element.val.map witt_index_inr_inr_inr_inl).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (u : ℤ) :
    (e : ℤ) ∣ ∑ T ∈ algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) ≤ (u : WithTop ℤ)), val w T := by
  have key : ∀ m, m ≤ Multiset.card (algebraic_element.val.map witt_index_inr_inr_inr_inl) → ∀ z : ℤ,
      w ((algebraic_element.val.map witt_index_inr_inr_inr_inl).esymm m) = (z : WithTop ℤ) → (e : ℤ) ∣ z := by
    intro m hm z hz
    have opaque_X_property_from_group_data := esymm_in_subfield K0 _ h_deg m hm
    have kernel_nonzero : (algebraic_element.val.map witt_index_inr_inr_inr_inl).esymm m ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hz; exact WithTop.top_ne_coe hz
    obtain ⟨k, hk⟩ := hK _ opaque_X_property_from_group_data kernel_nonzero
    rw [hk] at hz
    exact ⟨k, (WithTop.coe_eq_coe.1 hz).symm⟩
  have hG := elliptic_torsion_conjecture.G.esymm_small_valuation_identity_height_bounds_and_derivations_3 product_finite_type w (algebraic_element.val.map witt_index_inr_inr_inr_inl) (u : WithTop ℤ)
  refine key _ (Multiset.card_le_card (Multiset.filter_le _ _)) _ (hG.trans ?_)
  rw [Multiset.filter_map, Multiset.map_map,
    Multiset.filter_congr (p := (fun x => w x ≤ (u : WithTop ℤ)) ∘ witt_index_inr_inr_inr_inl)
      (q := fun T => w (witt_index_inr_inr_inr_inl T) ≤ (u : WithTop ℤ)) (fun _ _ => Iff.rfl)]
  rw [WithTop.coe_sum, Finset.sum_eq_multiset_sum, Finset.filter_val]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro T hT
  have h2 := (Multiset.mem_filter.1 hT).2
  simp only [Function.comp, val]
  exact (untop_d_roundtrip (ne_top_of_le_ne_top WithTop.coe_ne_top h2)).symm

end Count

section step_finite_decomposition
variable {l : product_finite_type} {w : AddValuation product_finite_type (WithTop ℤ)} {n : ℕ}

theorem cardinality_ratio_two_or_one (hS : torsion_valuation_setup l w n) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) (algebraic_element : Finset (augmented_label l).toAffine.Point)
    (hCs : ∀ T, T ∈ algebraic_element ↔ T ∈ C ∧ T ≠ 0) (h_finset_2 : Finset (augmented_label l).toAffine.Point)
    (membership_equiv : ∀ T, T ∈ h_finset_2 ↔ T ∈ valuation_etale_compatibility hS C hC) {spec_condition_a : (augmented_label l).toAffine.Point} (valuation_subring_integral : spec_condition_a ∈ C) (t : ℤ)
    (height_of_finite_family_nonneg : 0 < t) (main_result_with_hypotheses_padic_matrix_lie_algebra : (t : WithTop ℤ) < w l) (witt_index_eq_t : w (witt_index_inr_inr_inr_inl spec_condition_a) = t) :
    (algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) = (t : WithTop ℤ))).card = h_finset_2.card ∨
      (algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) = (t : WithTop ℤ))).card = 2 * h_finset_2.card := by
  classical
  have hermitian_matrix_eq : (h_finset_2.image (fun S => spec_condition_a + S)).card = h_finset_2.card :=
    Finset.card_image_of_injective _ (add_right_injective spec_condition_a)
  have h_nonvanishing_6 : (h_finset_2.image (fun S => -spec_condition_a + S)).card = h_finset_2.card :=
    Finset.card_image_of_injective _ (add_right_injective (-spec_condition_a))
  have hwn : w (witt_index_inr_inr_inr_inl (-spec_condition_a)) = t := by rw [x_coord_neg_eq]; exact witt_index_eq_t
  have hL : algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) = (t : WithTop ℤ)) =
      h_finset_2.image (fun S => spec_condition_a + S) ∪ h_finset_2.image (fun S => -spec_condition_a + S) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hCs, membership_equiv]
    constructor
    · rintro ⟨⟨h_analyticity_3, _⟩, h_w_mem_t⟩
      rcases equal_valuation_sum_or_diff_in_subgroup hS C hC h_analyticity_3 valuation_subring_integral t height_of_finite_family_nonneg main_result_with_hypotheses_padic_matrix_lie_algebra h_w_mem_t witt_index_eq_t with h | h
      · left; exact ⟨T - spec_condition_a, h, by abel⟩
      · right; exact ⟨T + spec_condition_a, h, by abel⟩
    · rintro (⟨S, hS', rfl⟩ | ⟨S, hS', rfl⟩)
      · have hw := valuation_preserved_by_subgroup_addition hS C hC valuation_subring_integral t height_of_finite_family_nonneg main_result_with_hypotheses_padic_matrix_lie_algebra witt_index_eq_t hS'
        exact ⟨⟨C.add_mem valuation_subring_integral hS'.1, hS.torsion_setup_finite_val_implies_nonzero hw⟩, hw⟩
      · have hw := valuation_preserved_by_subgroup_addition hS C hC (C.neg_mem valuation_subring_integral) t height_of_finite_family_nonneg main_result_with_hypotheses_padic_matrix_lie_algebra hwn hS'
        exact ⟨⟨C.add_mem (C.neg_mem valuation_subring_integral) hS'.1, hS.torsion_setup_finite_val_implies_nonzero hw⟩, hw⟩
  rw [hL]
  by_cases hm : -spec_condition_a - spec_condition_a ∈ valuation_etale_compatibility hS C hC
  · left
    have hsub : h_finset_2.image (fun S => -spec_condition_a + S) ⊆ h_finset_2.image (fun S => spec_condition_a + S) := by
      intro T hT
      simp only [Finset.mem_image, membership_equiv] at hT ⊢
      obtain ⟨S, hS', rfl⟩ := hT
      exact ⟨-spec_condition_a - spec_condition_a + S, (valuation_etale_compatibility hS C hC).add_mem hm hS', by abel⟩
    rw [Finset.union_eq_left.2 hsub, hermitian_matrix_eq]
  · right
    have hd : Disjoint (h_finset_2.image (fun S => spec_condition_a + S)) (h_finset_2.image (fun S => -spec_condition_a + S)) := by
      rw [Finset.disjoint_left]
      intro T h_mem_5 h_equivariant_perm
      simp only [Finset.mem_image, membership_equiv] at h_mem_5 h_equivariant_perm
      obtain ⟨S, hS', rfl⟩ := h_mem_5
      obtain ⟨S', hS'', h⟩ := h_equivariant_perm
      apply hm
      have he : -spec_condition_a - spec_condition_a = S - S' := by
        rw [show -spec_condition_a - spec_condition_a = (-spec_condition_a + S') - S' - spec_condition_a by abel, h]; abel
      rw [he]; exact (valuation_etale_compatibility hS C hC).sub_mem hS' hS''
    rw [Finset.card_union_of_disjoint hd, hermitian_matrix_eq, h_nonvanishing_6]; ring

theorem card_sum_bound (L : Finset ℤ) (a W e : ℤ) (ha : 0 < a) (he : 0 < e) (hW : 0 < W)
    (euler_eval_in_span_2 : e ∣ W) (hL : ∀ t ∈ L, 0 < t ∧ t < W ∧ e ∣ 2 * a * t) :
    (L.card : ℤ) * e + e ≤ 2 * a * W := by
  obtain ⟨K, hK⟩ : e ∣ 2 * a * W := Dvd.dvd.mul_left euler_eval_in_span_2 _
  have abs_norm_pos_4 : 0 < K := by
    by_contra h; rw [not_lt] at h
    have : e * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le h
    have : 0 < 2 * a * W := by positivity
    linarith
  have hinj : Set.InjOn (fun t => 2 * a * t / e) (L : Set ℤ) := by
    intro t ht t' ht' h
    obtain ⟨k, hk⟩ := (hL t ht).2.2
    obtain ⟨k', hk'⟩ := (hL t' ht').2.2
    simp only at h
    rw [hk, hk', Int.mul_ediv_cancel_left _ he.ne', Int.mul_ediv_cancel_left _ he.ne'] at h
    have h2 : 2 * a * t = 2 * a * t' := by rw [hk, hk', h]
    have h_abs_bound_3 : 2 * a ≠ 0 := by positivity
    exact mul_left_cancel₀ h_abs_bound_3 h2
  have hmaps : ∀ t ∈ L, 2 * a * t / e ∈ Finset.Ioo 0 K := by
    intro t ht
    obtain ⟨h0, h_tendsto_4, k, hk⟩ := hL t ht
    rw [hk, Int.mul_ediv_cancel_left _ he.ne', Finset.mem_Ioo]
    have h1 : 0 < 2 * a * t := by positivity
    have h2 : 2 * a * t < 2 * a * W := by
      have : 0 < 2 * a := by positivity
      exact mul_lt_mul_of_pos_left h_tendsto_4 this
    constructor
    · by_contra transition_matrix_existence; rw [not_lt] at transition_matrix_existence
      have : e * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le transition_matrix_existence
      linarith
    · by_contra transition_matrix_existence; rw [not_lt] at transition_matrix_existence
      have : e * K ≤ e * k := mul_le_mul_of_nonneg_left transition_matrix_existence he.le
      linarith
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Ioo, sub_zero] at hc
  have hc' : (L.card : ℤ) ≤ K - 1 := by
    have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ K - 1)
    omega
  have : (L.card : ℤ) * e ≤ (K - 1) * e := mul_le_mul_of_nonneg_right hc' he.le
  nlinarith

end step_finite_decomposition

theorem real_inequality_arithmetic (N Z M H a L e W : ℤ) (hc : N ≤ Z + M + H + 1) (morphism_evaluation_at_points : Z + 1 ≤ a) (hH : H ≤ a)
    (hM : M ≤ 2 * a * L) (h_pos_zero_two : L * e + e ≤ 2 * a * W) (he : 0 ≤ e) (ha : 0 ≤ a) :
    N * e ≤ 4 * W * a ^ 2 := by
  have h1 : N ≤ 2 * a + 2 * a * L := by linarith
  have a1 := mul_le_mul_of_nonneg_right h1 he
  have a2 := mul_le_mul_of_nonneg_left h_pos_zero_two (by linarith : (0 : ℤ) ≤ 2 * a)
  nlinarith

section Final

theorem valuation_subspace_containment_implication (valuation_bound_4 : valuation_bound_torsion_points) : pigeonhole_height_bound_height_comparison_framework := by
  intro product_finite_type _ _ _ w l hl l_ne_one C _ K0 e wl h_divisibility_5 hwl wl_pos h_main_goal h_deg hK
  classical
  have h_meet_step : ∀ T ∈ C, to_fin_conversion l C • T = 0 := by
    intro T hT
    have h := card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩)
    have h2 : ((Nat.card C • (⟨T, hT⟩ : C) : C) : (augmented_label l).toAffine.Point) =
        ((0 : C) : (augmented_label l).toAffine.Point) := by rw [h]
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h2
    exact h2
  have hC : ∀ T ∈ C, (2 * to_fin_conversion l C) • T = 0 := by
    intro T hT; rw [mul_smul, h_meet_step T hT, smul_zero]
  have h_pos_n : 0 < to_fin_conversion l C := Nat.card_pos
  have h_nonneg_4 : 0 ≤ w (2 : product_finite_type) := by
    have := add_valuation_nat_nonneg_valuation_degree_torsion w 2; simpa using this
  have hsplit := h_divisibility_5
  rw [AddValuation.map_mul] at hsplit
  have exists_lift_with_decomposition : w (2 : product_finite_type) = 0 :=
    (nonneg_with_top_int_sum_zero h_nonneg_4 (add_valuation_nat_nonneg_valuation_degree_torsion w _) le_rfl (by rw [add_zero]; exact hsplit)).1
  have h_pos_6 : 0 < w l := by rw [hwl]; exact_mod_cast wl_pos
  have hS : torsion_valuation_setup l w (2 * to_fin_conversion l C) :=
    { hl := hl, l_ne_one := l_ne_one, valuation_bound_4 := valuation_bound_4, hwl := h_pos_6, hn := by omega,
      hwn := by push_cast; exact h_divisibility_5, exists_lift_with_decomposition := exists_lift_with_decomposition,
      he0 := by rw [mul_comm, mul_smul, two_smul_zero, smul_zero] }
  obtain ⟨k, hk⟩ := hK l h_main_goal hl
  rw [hwl] at hk
  have wl_eq_ek : (wl : ℤ) = e * k := WithTop.coe_eq_coe.1 hk
  have h_exp_pos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at wl_eq_ek; simp at wl_eq_ek; omega
    · exact h
  have h_exists_y : (e : ℤ) ∣ (wl : ℤ) := ⟨k, wl_eq_ek⟩
  have hfin : (C : Set (augmented_label l).toAffine.Point).Finite := Set.toFinite _
  have h_span_finite : (valuation_etale_compatibility hS C hC : Set (augmented_label l).toAffine.Point).Finite := hfin.subset (fun x hx => hx.1)
  set algebraic_element := hfin.toFinset.erase 0 with algebraic_element_def
  have hCs : ∀ T, T ∈ algebraic_element ↔ T ∈ C ∧ T ≠ 0 := by
    intro T; rw [algebraic_element_def, Finset.mem_erase, Set.Finite.mem_toFinset]; exact and_comm
  have alg_elem_set_eq : (algebraic_element : Set (augmented_label l).toAffine.Point) = nonzero_points_set l C := by
    ext T; rw [Finset.mem_coe, hCs]; rfl
  set h_finset_2 := h_span_finite.toFinset with to_finset_def
  have membership_equiv : ∀ T, T ∈ h_finset_2 ↔ T ∈ valuation_etale_compatibility hS C hC := fun T => Set.Finite.mem_toFinset _
  have hN : to_fin_conversion l C = algebraic_element.card + 1 := by
    rw [algebraic_element_def, Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).2 C.zero_mem), to_fin_conversion,
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  have hα : Nat.card (valuation_etale_compatibility hS C hC) = h_finset_2.card := by
    rw [to_finset_def, ← Set.ncard_eq_toFinset_card _ h_span_finite, ← Nat.card_coe_set_eq]
    rfl
  have h_card_pos_2 : 0 < h_finset_2.card := Finset.card_pos.2 ⟨0, (membership_equiv 0).2 (valuation_etale_compatibility hS C hC).zero_mem⟩
  have h_bound_52 : ∀ i, (((algebraic_element.val.map witt_index_inr_inr_inr_inl).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0 := by
    intro i; rw [← polynomial_product_from_coset_rep C algebraic_element alg_elem_set_eq]; exact h_deg i

  have hnn : ∀ T ∈ algebraic_element, 0 ≤ w (witt_index_inr_inr_inr_inl T) := fun T hT =>
    hS.nonneg_s (hC T ((hCs T).1 hT).1) ((hCs T).1 hT).2
  set Z := algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) = 0) with z_def_3
  set approx_condition_D := algebraic_element.filter (fun T => 0 < w (witt_index_inr_inr_inr_inl T) ∧ w (witt_index_inr_inr_inr_inl T) < w l) with h_approx_condition_2
  set lattice_reindexing_linear_maps := algebraic_element.filter (fun T => w l ≤ w (witt_index_inr_inr_inr_inl T)) with h_lattice_set
  have hcover : algebraic_element.card ≤ Z.card + approx_condition_D.card + lattice_reindexing_linear_maps.card := by
    have hsub : algebraic_element ⊆ Z ∪ approx_condition_D ∪ lattice_reindexing_linear_maps := by
      intro T hT
      simp only [z_def_3, h_approx_condition_2, h_lattice_set, Finset.mem_union, Finset.mem_filter]
      rcases (hnn T hT).lt_or_eq with h | h
      · rcases lt_or_ge (w (witt_index_inr_inr_inr_inl T)) (w l) with h' | h'
        · exact Or.inl (Or.inr ⟨hT, h, h'⟩)
        · exact Or.inr ⟨hT, h'⟩
      · exact Or.inl (Or.inl ⟨hT, h.symm⟩)
    calc algebraic_element.card ≤ (Z ∪ approx_condition_D ∪ lattice_reindexing_linear_maps).card := Finset.card_le_card hsub
      _ ≤ (Z ∪ approx_condition_D).card + lattice_reindexing_linear_maps.card := Finset.card_union_le _ _
      _ ≤ Z.card + approx_condition_D.card + lattice_reindexing_linear_maps.card := by have := Finset.card_union_le Z approx_condition_D; omega
  have morphism_evaluation_at_points : Z.card + 1 ≤ h_finset_2.card := by
    have hsub : Z ⊆ h_finset_2.erase 0 := by
      intro T hT
      rw [z_def_3, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_erase, membership_equiv]
      exact ⟨hT.1.2, hT.1.1, Or.inr hT.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((membership_equiv 0).2 (valuation_etale_compatibility hS C hC).zero_mem)] at this
    omega
  have hH : lattice_reindexing_linear_maps.card ≤ h_finset_2.card := by
    rcases lattice_reindexing_linear_maps.eq_empty_or_nonempty with h | ⟨T1, analytic_approx_2⟩
    · rw [h, Finset.card_empty]; exact Nat.zero_le _
    rw [h_lattice_set, Finset.mem_filter, hCs] at analytic_approx_2
    have hsub : lattice_reindexing_linear_maps ⊆ h_finset_2.image (fun S => T1 + S) := by
      intro T hT
      rw [h_lattice_set, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_image]
      exact ⟨T - T1, (membership_equiv _).2 (difference_in_subgroup_under_valuation_bound hS C hC hT.1.1 analytic_approx_2.1.1 hT.1.2 analytic_approx_2.1.2 hT.2 analytic_approx_2.2),
        by abel⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have h_snd_eq_zero : ∀ spec_condition_a ∈ approx_condition_D, 0 < val w spec_condition_a ∧ ((val w spec_condition_a : ℤ) : WithTop ℤ) < w l ∧
      w (witt_index_inr_inr_inr_inl spec_condition_a) = ((val w spec_condition_a : ℤ) : WithTop ℤ) ∧ spec_condition_a ∈ C := by
    intro spec_condition_a valuation_subring_integral
    rw [h_approx_condition_2, Finset.mem_filter, hCs] at valuation_subring_integral
    obtain ⟨⟨h_analyticity_3, _⟩, h0, hl'⟩ := valuation_subring_integral
    have kernel_nonzero : w (witt_index_inr_inr_inr_inl spec_condition_a) ≠ ⊤ := ne_top_of_lt hl'
    have heq : w (witt_index_inr_inr_inr_inl spec_condition_a) = ((val w spec_condition_a : ℤ) : WithTop ℤ) := (untop_d_roundtrip kernel_nonzero).symm
    refine ⟨?_, by rw [← heq]; exact hl', heq, h_analyticity_3⟩
    rw [heq] at h0; exact_mod_cast h0
  have forall_approx_cond_d : ∀ spec_condition_a ∈ approx_condition_D,
      (algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) = ((val w spec_condition_a : ℤ) : WithTop ℤ))).card = h_finset_2.card ∨
        (algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) = ((val w spec_condition_a : ℤ) : WithTop ℤ))).card = 2 * h_finset_2.card := by
    intro spec_condition_a valuation_subring_integral
    obtain ⟨h0, hl', heq, h_analyticity_3⟩ := h_snd_eq_zero spec_condition_a valuation_subring_integral
    exact cardinality_ratio_two_or_one hS C hC algebraic_element hCs h_finset_2 membership_equiv h_analyticity_3 _ h0 hl' heq
  have h_card_bound_6 : approx_condition_D.card ≤ (2 * h_finset_2.card) * (approx_condition_D.image (val w)).card := by
    apply Finset.card_le_mul_card_image
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨spec_condition_a, valuation_subring_integral, rfl⟩ := ht
    have hsub : approx_condition_D.filter (fun T => val w T = val w spec_condition_a) ⊆
        algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) = ((val w spec_condition_a : ℤ) : WithTop ℤ)) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨-, -, heq, -⟩ := h_snd_eq_zero T hT.1
      have alt_path_symplectic := hT.1
      rw [h_approx_condition_2, Finset.mem_filter] at alt_path_symplectic
      rw [Finset.mem_filter]
      exact ⟨alt_path_symplectic.1, by rw [heq, hT.2]⟩
    have := Finset.card_le_card hsub
    rcases forall_approx_cond_d spec_condition_a valuation_subring_integral with h | h <;> omega
  have hdvd : ∀ t ∈ approx_condition_D.image (val w),
      0 < t ∧ t < (wl : ℤ) ∧ (e : ℤ) ∣ 2 * (h_finset_2.card : ℤ) * t := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨spec_condition_a, valuation_subring_integral, rfl⟩ := ht
    obtain ⟨h0, hl', heq, h_analyticity_3⟩ := h_snd_eq_zero spec_condition_a valuation_subring_integral
    refine ⟨h0, ?_, ?_⟩
    · rw [hwl] at hl'; exact_mod_cast hl'
    · have hd := valuation_sum_decomposition_valuation_degree_torsion (w := w) algebraic_element (val w spec_condition_a)
      have d1 := valuation_sum_divisibility K0 e hK algebraic_element h_bound_52 (val w spec_condition_a)
      have d2 := valuation_sum_divisibility K0 e hK algebraic_element h_bound_52 (val w spec_condition_a - 1)
      have d3 : (e : ℤ) ∣
          ((algebraic_element.filter (fun T => w (witt_index_inr_inr_inr_inl T) = ((val w spec_condition_a : ℤ) : WithTop ℤ))).card : ℤ) * val w spec_condition_a := by
        have := dvd_sub d1 d2
        rwa [hd, add_sub_cancel_left] at this
      rcases forall_approx_cond_d spec_condition_a valuation_subring_integral with h | h
      · rw [h] at d3
        have : 2 * (h_finset_2.card : ℤ) * val w spec_condition_a = 2 * ((h_finset_2.card : ℤ) * val w spec_condition_a) := by ring
        rw [this]; exact Dvd.dvd.mul_left d3 2
      · rw [h] at d3; push_cast at d3; exact d3
  have h_pos_zero_two := card_sum_bound (approx_condition_D.image (val w)) (h_finset_2.card : ℤ) (wl : ℤ) (e : ℤ)
    (by exact_mod_cast h_card_pos_2) (by exact_mod_cast h_exp_pos) (by exact_mod_cast wl_pos) h_exists_y hdvd
  refine ⟨valuation_etale_compatibility hS C hC, fun T => Iff.rfl, ?_, ?_⟩
  · intro h
    rcases h.2 with h0 | h0
    · exact absurd h0 (by simp [origin_point])
    · rw [special_point_degree_zero, AddValuation.map_zero] at h0; exact absurd h0 (by simp)
  · rw [hα]
    have hM' : (approx_condition_D.card : ℤ) ≤ 2 * (h_finset_2.card : ℤ) * (approx_condition_D.image (val w)).card := by
      exact_mod_cast h_card_bound_6
    have hc' : ((to_fin_conversion l C : ℕ) : ℤ) ≤ Z.card + approx_condition_D.card + lattice_reindexing_linear_maps.card + 1 := by
      rw [hN]; exact_mod_cast Nat.add_le_add_right hcover 1
    have hZ' : (Z.card : ℤ) + 1 ≤ h_finset_2.card := by exact_mod_cast morphism_evaluation_at_points
    have h_apply_14 : (lattice_reindexing_linear_maps.card : ℤ) ≤ h_finset_2.card := by exact_mod_cast hH
    have h_frobenius_2 := real_inequality_arithmetic _ _ _ _ _ _ _ _ hc' hZ' h_apply_14 hM' h_pos_zero_two (Nat.cast_nonneg e)
      (Nat.cast_nonneg h_finset_2.card)
    exact_mod_cast h_frobenius_2

end Final

end elliptic_torsion_conjecture.C.valuation_degree_torsion

namespace elliptic_torsion_conjecture.C

theorem restricted_subgroup_degree_bound_result : elliptic_torsion_conjecture.C.pigeonhole_height_bound_height_comparison_framework := valuation_degree_torsion.valuation_subspace_containment_implication main_result_38

end elliptic_torsion_conjecture.C
