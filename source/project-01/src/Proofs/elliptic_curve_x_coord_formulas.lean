import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.elliptic_curve_torsion_frame

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.C.x_coordinate_identities

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {product_finite_type : Type} [Field product_finite_type] [DecidableEq product_finite_type]

theorem hensel_lemma_uniqueness (l : product_finite_type) {x y : product_finite_type} (h : (augmented_label l).toAffine.Nonsingular x y) :
    y ^ 2 = x ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * x ^ 2 + l * x := by
  have e := h.1
  rw [equation_iff] at e
  simp [augmented_label] at e
  linear_combination e

theorem neg_y_formula (l x y : product_finite_type) : (augmented_label l).toAffine.negY x y = -y := by
  simp [negY, augmented_label]

theorem poly_f_eval (l x : product_finite_type) : (f l).eval x = x ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * x ^ 2 + l * x := by
  simp [f, a_le_t_minus_invR_times_J_t_eq_one]
  ring

theorem x_coord_negation (l : product_finite_type) (T : (augmented_label l).toAffine.Point) : witt_index_inr_inr_inr_inl (-T) = witt_index_inr_inr_inr_inl T := by
  rcases T with _ | ⟨x, y, h⟩ <;> rfl

theorem x_coord_zero_point (l : product_finite_type) : witt_index_inr_inr_inr_inl (0 : (augmented_label l).toAffine.Point) = 0 := rfl

theorem computable_pair_computable_function_closure_5_2 (l valid_pair_predicate sup_over_finset real_part imag_part : product_finite_type) (hS : (augmented_label l).toAffine.Nonsingular valid_pair_predicate sup_over_finset)
    (hT : (augmented_label l).toAffine.Nonsingular real_part imag_part) (hx : valid_pair_predicate ≠ real_part) :
    witt_index_inr_inr_inr_inl (Point.some valid_pair_predicate sup_over_finset hS + Point.some real_part imag_part hT) * (valid_pair_predicate - real_part) ^ 2 =
      (sup_over_finset - imag_part) ^ 2 - (a_le_t_minus_invR_times_J_t_eq_one l + valid_pair_predicate + real_part) * (valid_pair_predicate - real_part) ^ 2 := by
  rw [Point.add_some (fun h => hx h.1)]
  have hs : valid_pair_predicate - real_part ≠ 0 := sub_ne_zero.mpr hx
  simp only [witt_index_inr_inr_inr_inl, addX, slope_of_X_ne hx]
  simp only [augmented_label]
  field_simp
  ring

theorem product_upper_set (c u v : product_finite_type) : Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
    Polynomial.C c * X ^ 2 - Polynomial.C (c * (u + v)) * X + Polynomial.C (c * u * v) := by
  simp only [map_add, map_mul]
  ring

end

end elliptic_torsion_conjecture.C.x_coordinate_identities

namespace elliptic_torsion_conjecture.C.x_coordinate_identities

open Polynomial WeierstrassCurve.Affine

noncomputable section

variable {product_finite_type : Type} [Field product_finite_type] [DecidableEq product_finite_type]

theorem x_coord_subtraction_formula (l valid_pair_predicate sup_over_finset real_part imag_part : product_finite_type) (hS : (augmented_label l).toAffine.Nonsingular valid_pair_predicate sup_over_finset)
    (hT : (augmented_label l).toAffine.Nonsingular real_part imag_part) (hx : valid_pair_predicate ≠ real_part) :
    witt_index_inr_inr_inr_inl (Point.some valid_pair_predicate sup_over_finset hS - Point.some real_part imag_part hT) * (valid_pair_predicate - real_part) ^ 2 =
      (sup_over_finset + imag_part) ^ 2 - (a_le_t_minus_invR_times_J_t_eq_one l + valid_pair_predicate + real_part) * (valid_pair_predicate - real_part) ^ 2 := by
  rw [sub_eq_add_neg, Point.neg_some, computable_pair_computable_function_closure_5_2 l valid_pair_predicate sup_over_finset real_part _ hS _ hx, neg_y_formula]
  ring

theorem x_coord_injective_on_nontrivial (l : product_finite_type) (S T : (augmented_label l).toAffine.Point) (hS0 : S ≠ 0) (valuation_subring_integral : T ≠ 0) (h1 : S ≠ T)
    (h2 : S ≠ -T) : witt_index_inr_inr_inr_inl S ≠ witt_index_inr_inr_inr_inl T := by
  rcases S with _ | ⟨valid_pair_predicate, sup_over_finset, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨real_part, imag_part, hT⟩
  · exact absurd rfl valuation_subring_integral
  intro hx
  rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
  · exact h1 h
  · exact h2 h

theorem sparse_poly_sum_products (l : product_finite_type) (S T : (augmented_label l).toAffine.Point) (hS0 : S ≠ 0) (valuation_subring_integral : T ≠ 0)
    (hx : witt_index_inr_inr_inr_inl S ≠ witt_index_inr_inr_inr_inl T) :
    witt_index_inr_inr_inr_inl (S + T) * witt_index_inr_inr_inr_inl (S - T) * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) ^ 2 = (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l) ^ 2 ∧
      (witt_index_inr_inr_inr_inl (S + T) + witt_index_inr_inr_inr_inl (S - T)) * (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) ^ 2 =
        2 * (witt_index_inr_inr_inr_inl S + witt_index_inr_inr_inr_inl T) * (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T + l) + 4 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T := by
  rcases S with _ | ⟨valid_pair_predicate, sup_over_finset, hS⟩
  · exact absurd rfl hS0
  rcases T with _ | ⟨real_part, imag_part, hT⟩
  · exact absurd rfl valuation_subring_integral
  have hx' : valid_pair_predicate ≠ real_part := hx
  have hP := computable_pair_computable_function_closure_5_2 l valid_pair_predicate sup_over_finset real_part imag_part hS hT hx'
  have hM := x_coord_subtraction_formula l valid_pair_predicate sup_over_finset real_part imag_part hS hT hx'
  have C_times_plus_T_pow := hensel_lemma_uniqueness l hS
  have eT := hensel_lemma_uniqueness l hT
  have pfaffian_as_determinant_of_submatrix : (valid_pair_predicate - real_part) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx')
  show _ * _ * (valid_pair_predicate - real_part) ^ 2 = (valid_pair_predicate * real_part - l) ^ 2 ∧ (_ + _) * (valid_pair_predicate - real_part) ^ 2 =
    2 * (valid_pair_predicate + real_part) * (valid_pair_predicate * real_part + l) + 4 * a_le_t_minus_invR_times_J_t_eq_one l * valid_pair_predicate * real_part
  constructor
  · apply mul_right_cancel₀ pfaffian_as_determinant_of_submatrix
    linear_combination (witt_index_inr_inr_inr_inl (Point.some valid_pair_predicate sup_over_finset hS - Point.some real_part imag_part hT) * (valid_pair_predicate - real_part) ^ 2) * hP +
      ((sup_over_finset - imag_part) ^ 2 - (a_le_t_minus_invR_times_J_t_eq_one l + valid_pair_predicate + real_part) * (valid_pair_predicate - real_part) ^ 2) * hM +
      ((sup_over_finset ^ 2 - imag_part ^ 2 + (valid_pair_predicate ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * valid_pair_predicate ^ 2 + l * valid_pair_predicate) - (real_part ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * real_part ^ 2 + l * real_part)) -
        2 * (a_le_t_minus_invR_times_J_t_eq_one l + valid_pair_predicate + real_part) * (valid_pair_predicate - real_part) ^ 2) * C_times_plus_T_pow +
      (-(sup_over_finset ^ 2 - imag_part ^ 2 + (valid_pair_predicate ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * valid_pair_predicate ^ 2 + l * valid_pair_predicate) - (real_part ^ 3 + a_le_t_minus_invR_times_J_t_eq_one l * real_part ^ 2 + l * real_part)) -
        2 * (a_le_t_minus_invR_times_J_t_eq_one l + valid_pair_predicate + real_part) * (valid_pair_predicate - real_part) ^ 2) * eT
  · linear_combination hP + hM + 2 * C_times_plus_T_pow + 2 * eT

theorem x_coord_doubling_formula (l : product_finite_type) (T : (augmented_label l).toAffine.Point) (valuation_subring_integral : T ≠ 0) (h2 : T + T ≠ 0) :
    (f l).eval (witt_index_inr_inr_inr_inl T) ≠ 0 ∧ 4 * (f l).eval (witt_index_inr_inr_inr_inl T) ≠ 0 ∧
      witt_index_inr_inr_inr_inl (T + T) = (witt_index_inr_inr_inr_inl T ^ 2 - l) ^ 2 / (4 * (f l).eval (witt_index_inr_inr_inr_inl T)) := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl valuation_subring_integral
  have hy : y ≠ (augmented_label l).toAffine.negY x y := fun hy => h2 (Point.add_of_Y_eq rfl hy)
  have hneg := neg_y_formula l x y
  have hD : y - -y ≠ 0 := by rw [← hneg]; exact sub_ne_zero.mpr hy
  have e := hensel_lemma_uniqueness l h
  have h4 : 4 * (f l).eval x = (y - -y) ^ 2 := by rw [poly_f_eval]; linear_combination (-4) * e
  have h_eval_ne_zero_6 : 4 * (f l).eval x ≠ 0 := by rw [h4]; exact pow_ne_zero 2 hD
  refine ⟨fun h0 => h_eval_ne_zero_6 (by change (f l).eval x = 0 at h0; rw [h0, mul_zero]), h_eval_ne_zero_6, ?_⟩
  rw [Point.add_some (fun h' => hy h'.2)]
  show addX _ x x _ = (x ^ 2 - l) ^ 2 / (4 * (f l).eval x)
  set L := (augmented_label l).toAffine.slope x x y y with hessian_def
  have hL : L * (y - -y) = 3 * x ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x + l := by
    rw [hessian_def, slope_of_Y_ne rfl hy, hneg, div_mul_cancel₀ _ hD]
    simp [augmented_label]
  rw [eq_div_iff h_eval_ne_zero_6, poly_f_eval]
  simp only [addX, augmented_label]
  linear_combination (L * (y - -y) + (3 * x ^ 2 + 2 * a_le_t_minus_invR_times_J_t_eq_one l * x + l)) * hL - 4 * L ^ 2 * e

theorem x_coord_two_torsion_sum (l : product_finite_type) (hl : l ≠ 0) (T : (augmented_label l).toAffine.Point) (valuation_subring_integral : T ≠ 0)
    (h_one_le_t_pow : T ≠ origin_point l hl) : witt_index_inr_inr_inr_inl (T + origin_point l hl) = l / witt_index_inr_inr_inr_inl T := by
  rcases T with _ | ⟨x, y, h⟩
  · exact absurd rfl valuation_subring_integral
  have e := hensel_lemma_uniqueness l h
  have hx : x ≠ 0 := by
    intro hx0
    apply h_one_le_t_pow
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [e, hx0]; ring
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    simp only [origin_point, Point.some.injEq]
    exact ⟨hx0, hy0⟩
  show witt_index_inr_inr_inr_inl (Point.some x y h + Point.some 0 0 _) = l / x
  rw [Point.add_some (fun h' => hx h'.1)]
  show addX _ x 0 _ = l / x
  set L := (augmented_label l).toAffine.slope x 0 y 0 with hessian_def
  have hx' : x - 0 ≠ 0 := by rw [sub_zero]; exact hx
  have hL : L * (x - 0) = y - 0 := by rw [hessian_def, slope_of_X_ne hx, div_mul_cancel₀ _ hx']
  rw [eq_div_iff hx]
  simp only [addX, augmented_label]
  apply mul_left_cancel₀ hx
  linear_combination (L * (x - 0) + (y - 0)) * hL + e

theorem eval_f_expansion (l x : product_finite_type) :
    2 * (x + x) * (x * x + l) + 4 * a_le_t_minus_invR_times_J_t_eq_one l * x * x = 4 * (f l).eval x := by
  rw [poly_f_eval]; ring

theorem poly_factor_with_sum_prod (c b s2 u v : product_finite_type) (h1 : c * (u + v) = b) (h2 : c * u * v = s2) :
    Polynomial.C c * (X - Polynomial.C u) * (X - Polynomial.C v) =
      Polynomial.C c * X ^ 2 - Polynomial.C b * X + Polynomial.C s2 := by
  rw [product_upper_set, h1, h2]

theorem doubling_inverse_identity [CharZero product_finite_type] (l : product_finite_type) (T : (augmented_label l).toAffine.Point) (valuation_subring_integral : T ≠ 0)
    (hc : witt_index_inr_inr_inr_inl T * witt_index_inr_inr_inr_inl T ≠ l) :
    (T + T ≠ 0 → witt_index_inr_inr_inr_inl (T + T) ≠ 0) ∧
      (witt_index_inr_inr_inr_inl T * witt_index_inr_inr_inr_inl T - l) ^ 2 * (witt_index_inr_inr_inr_inl (T + T))⁻¹ = 4 * (f l).eval (witt_index_inr_inr_inr_inl T) := by
  have norm_inv_two_complex_le_one : (witt_index_inr_inr_inr_inl T ^ 2 - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr (by rw [sq]; exact hc))
  by_cases h2 : T + T = 0
  · refine ⟨fun h => absurd h2 h, ?_⟩
    rw [h2, x_coord_zero_point, inv_zero, mul_zero]
    rcases T with _ | ⟨x, y, h⟩
    · exact absurd rfl valuation_subring_integral
    have hy : y = (augmented_label l).toAffine.negY x y := by
      by_contra hy
      rw [Point.add_some (fun h' => hy h'.2)] at h2
      exact Point.some_ne_zero _ h2
    rw [neg_y_formula] at hy
    have hy0 : y = 0 := by
      have : (2 : product_finite_type) * y = 0 := by linear_combination hy
      exact (mul_eq_zero.mp this).resolve_left two_ne_zero
    have e := hensel_lemma_uniqueness l h
    show 0 = 4 * (f l).eval x
    rw [poly_f_eval]
    rw [hy0] at e
    linear_combination 4 * e
  · obtain ⟨hf, h_eval_ne_zero_6, hx2⟩ := x_coord_doubling_formula l T valuation_subring_integral h2
    have kernel_nonzero : witt_index_inr_inr_inr_inl (T + T) ≠ 0 := by rw [hx2]; exact div_ne_zero norm_inv_two_complex_le_one h_eval_ne_zero_6
    refine ⟨fun _ => kernel_nonzero, ?_⟩
    rw [hx2, inv_div, show (witt_index_inr_inr_inr_inl T * witt_index_inr_inr_inr_inl T - l) ^ 2 = (witt_index_inr_inr_inr_inl T ^ 2 - l) ^ 2 by ring,
      mul_div_cancel₀ _ norm_inv_two_complex_le_one]

end

end elliptic_torsion_conjecture.C.x_coordinate_identities

namespace elliptic_torsion_conjecture.C

open Polynomial WeierstrassCurve.Affine

theorem x_coordinate_addition_subtraction_identities : x_coord_addition_subtraction_identities := by
  intro product_finite_type _ _ _ l _ _ S T hS0 valuation_subring_integral h1 h2
  exact x_coordinate_identities.sparse_poly_sum_products l S T hS0 valuation_subring_integral (x_coordinate_identities.x_coord_injective_on_nontrivial l S T hS0 valuation_subring_integral h1 h2)

theorem solutions_are_algebraic_abc_hecke_algebraicity_2 : solutions_are_algebraic_abc_hecke_algebraicity_3 := by
  intro product_finite_type _ l valid_pair_predicate real_part
  simp [f, a_le_t_minus_invR_times_J_t_eq_one]
  ring

theorem doubling_x_coordinate_formula_torsion_valuation_bounds_3 : doubling_x_coordinate_formula_torsion_valuation_bounds_2 := by
  intro product_finite_type _ _ _ l _ _ T valuation_subring_integral h2
  rw [two_nsmul] at h2 ⊢
  obtain ⟨hf, _, hx⟩ := x_coordinate_identities.x_coord_doubling_formula l T valuation_subring_integral h2
  exact ⟨hf, hx⟩

theorem two_torsion_translation_formula_torsion_valuation_bounds_3 : two_torsion_translation_formula_torsion_valuation_bounds_2 := by
  intro product_finite_type _ _ _ l hl _ T valuation_subring_integral h_one_le_t_pow
  exact x_coordinate_identities.x_coord_two_torsion_sum l hl T valuation_subring_integral h_one_le_t_pow

theorem sum_difference_polynomial_factorization_torsion_valuation_bounds_3 : sum_difference_polynomial_factorization_torsion_valuation_bounds_2 := by
  intro product_finite_type _ _ _ l _ _ S T hS0 valuation_subring_integral hc
  by_cases hx : witt_index_inr_inr_inr_inl S = witt_index_inr_inr_inr_inl T
  · rcases S with _ | ⟨valid_pair_predicate, sup_over_finset, hS⟩
    · exact absurd rfl hS0
    rcases T with _ | ⟨real_part, imag_part, hT⟩
    · exact absurd rfl valuation_subring_integral
    rcases (Point.X_eq_iff (h₁ := hS) (h₂ := hT)).mp hx with h | h
    · rw [h] at hc ⊢
      obtain ⟨kernel_nonzero, hmul⟩ := x_coordinate_identities.doubling_inverse_identity l _ valuation_subring_integral hc
      rw [sub_self, x_coordinate_identities.x_coord_zero_point, inv_zero]
      refine ⟨kernel_nonzero, fun h' => absurd rfl h', x_coordinate_identities.poly_factor_with_sum_prod _ _ _ _ _ ?_ ?_⟩
      · rw [add_zero, hmul, x_coordinate_identities.eval_f_expansion]
      · rw [mul_zero, sub_self]; ring
    · rw [h] at hc ⊢
      rw [x_coordinate_identities.x_coord_negation] at hc
      obtain ⟨kernel_nonzero, hmul⟩ := x_coordinate_identities.doubling_inverse_identity l _ valuation_subring_integral hc
      rw [neg_add_cancel, show -Point.some real_part imag_part hT - Point.some real_part imag_part hT =
        -(Point.some real_part imag_part hT + Point.some real_part imag_part hT) by abel]
      simp only [x_coordinate_identities.x_coord_negation, x_coordinate_identities.x_coord_zero_point, inv_zero]
      refine ⟨fun h' => absurd rfl h', fun h' => kernel_nonzero (fun h2 => h' (by rw [h2, neg_zero])),
        x_coordinate_identities.poly_factor_with_sum_prod _ _ _ _ _ ?_ ?_⟩
      · rw [zero_add, hmul, x_coordinate_identities.eval_f_expansion]
      · rw [mul_zero, sub_self]; ring
  · obtain ⟨hp, hs⟩ := x_coordinate_identities.sparse_poly_sum_products l S T hS0 valuation_subring_integral hx
    have hc0 : (witt_index_inr_inr_inr_inl S * witt_index_inr_inr_inr_inl T - l) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hc)
    have hs0 : (witt_index_inr_inr_inr_inl S - witt_index_inr_inr_inr_inl T) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hx)
    have hP : witt_index_inr_inr_inr_inl (S + T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    have hM : witt_index_inr_inr_inr_inl (S - T) ≠ 0 := by intro h0; apply hc0; rw [← hp, h0]; ring
    refine ⟨fun _ => hP, fun _ => hM, x_coordinate_identities.poly_factor_with_sum_prod _ _ _ _ _ ?_ ?_⟩
    · rw [← hp, ← hs]; field_simp; ring
    · rw [← hp]; field_simp

end elliptic_torsion_conjecture.C
