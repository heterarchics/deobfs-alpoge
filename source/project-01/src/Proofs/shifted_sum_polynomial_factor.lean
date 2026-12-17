import Mathlib
import Proofs.weierstrass_curve_points
import Proofs.isogeny_rational_function_weierstrass
import Proofs.rational_function_eval
import Proofs.elliptic_curve_torsion_frame
import Proofs.elliptic_curve_x_coord_formulas
import Proofs.weierstrass_p_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.C.polynomial_erase_product

open Polynomial WeierstrassCurve.Affine elliptic_torsion_conjecture.V.ratfunc_eval_subgroup

noncomputable section

variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type]

def discr_abs_ge_one (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (T : (augmented_label l).toAffine.Point) :
    product_finite_type[X] :=
  ∏ T' ∈ (nonzero_points_finite l C).toFinset.erase T, (X - Polynomial.C (witt_index_inr_inr_inr_inl T'))

def poly_g_nonvanishing (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (T : (augmented_label l).toAffine.Point) :
    product_finite_type[X] :=
  ∏ T' ∈ ((nonzero_points_finite l C).toFinset.erase T).erase (-T), (X - Polynomial.C (witt_index_inr_inr_inr_inl T'))

def second_projection_is_family (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (a : product_finite_type) : product_finite_type :=
  a + ∑ T ∈ (nonzero_points_finite l C).toFinset,
    ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) + 2 * (f l).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) ^ 2)

def central_element (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (a : product_finite_type) : product_finite_type :=
  1 + ∑ T ∈ (nonzero_points_finite l C).toFinset,
    (-((derivative (f l)).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) ^ 2) - 4 * (f l).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) ^ 3)

def sum_of_coefficients (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] : product_finite_type[X] :=
  (X - Polynomial.C (second_projection_is_family l C 0)) * dense_predicate l C +
    ∑ T ∈ (nonzero_points_finite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) * discr_abs_ge_one l C T +
        Polynomial.C (2 * (f l).eval (witt_index_inr_inr_inr_inl T)) * poly_g_nonvanishing l C T)

theorem eval_zero_at_self_negation_point (l : product_finite_type) (T : (augmented_label l).toAffine.Point) (h : -T = T) : (f l).eval (witt_index_inr_inr_inr_inl T) = 0 := by
  rcases T with _ | ⟨x, y, hxy⟩
  · simp [witt_index_inr_inr_inr_inl, f_eval]
  · rw [Point.neg_some, Point.some.injEq, x_coordinate_identities.neg_y_formula] at h
    have hy : y = 0 := by linear_combination -h.2 / 2
    have he := x_coordinate_identities.hensel_lemma_uniqueness l hxy
    rw [hy] at he
    simp only [witt_index_inr_inr_inr_inl, f_eval, a_le_t_minus_invR_times_J_t_eq_one] at he ⊢
    linear_combination -he

theorem linear_factor_times_erase_product (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (T : (augmented_label l).toAffine.Point) (hT : T ∈ (nonzero_points_finite l C).toFinset) :
    (X - Polynomial.C (witt_index_inr_inr_inr_inl T)) * discr_abs_ge_one l C T = dense_predicate l C := by
  rw [discr_abs_ge_one, Finset.mul_prod_erase _ (fun T' => X - Polynomial.C (witt_index_inr_inr_inr_inl T')) hT, polynomial_erase_product.polynomial_product_formula]

theorem squared_factor_times_erase_product (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (T : (augmented_label l).toAffine.Point) (hT : T ∈ (nonzero_points_finite l C).toFinset) (hn : -T ≠ T) :
    (X - Polynomial.C (witt_index_inr_inr_inr_inl T)) ^ 2 * poly_g_nonvanishing l C T = dense_predicate l C := by
  have hm : -T ∈ (nonzero_points_finite l C).toFinset.erase T := by
    rw [Finset.mem_erase]
    refine ⟨hn, ?_⟩
    rw [mem_nonzero_finset_iff] at hT ⊢
    exact ⟨C.neg_mem hT.1, neg_ne_zero.mpr hT.2⟩
  have e := Finset.mul_prod_erase _ (fun T' => (X - Polynomial.C (witt_index_inr_inr_inr_inl T'))) hm
  rw [← linear_factor_times_erase_product l C T hT, discr_abs_ge_one, ← e, poly_g_nonvanishing, x_coord_neg_eq]
  ring

theorem algebraic_identity_d_e (D D' u p1 field_extension_valuation_closure p2 existence_of_t_and_pi d e : product_finite_type) (hu : u ≠ 0) (h1 : u * p1 = D) (h2 : p1 + u * field_extension_valuation_closure = D')
    (im_lower_bound_relaxation : (u ^ 2 * p2 = D ∧ 2 * u * p2 + u ^ 2 * existence_of_t_and_pi = D') ∨ e = 0) :
    d * p1 + 2 * e * p2 = D * (d / u + 2 * e / u ^ 2) ∧
      d * field_extension_valuation_closure + 2 * e * existence_of_t_and_pi = D' * (d / u + 2 * e / u ^ 2) + D * (-(d / u ^ 2) - 4 * e / u ^ 3) := by
  subst h1 h2
  have integral_valued_implies_bounded_denominator : field_extension_valuation_closure * u = u * field_extension_valuation_closure := by ring
  rcases im_lower_bound_relaxation with ⟨h3, h4⟩ | rfl
  · have hp2 : p2 * u = p1 := by
      apply mul_left_cancel₀ hu
      linear_combination h3
    have norm_inv_two_rat_le_one : existence_of_t_and_pi * u ^ 2 = u * field_extension_valuation_closure - p1 := by linear_combination h4 - 2 * hp2
    have central_idempotent_axioms_conclusion : p2 = p1 / u := by rw [eq_div_iff hu]; exact hp2
    have truncated_expansion : existence_of_t_and_pi = (u * field_extension_valuation_closure - p1) / u ^ 2 := by rw [eq_div_iff (pow_ne_zero 2 hu)]; exact norm_inv_two_rat_le_one
    rw [central_idempotent_axioms_conclusion, truncated_expansion]
    constructor <;> (field_simp; try ring)
  · constructor <;> (field_simp; try ring)

theorem division_polynomial_monic (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    (dense_predicate l C).Monic ∧ (dense_predicate l C).natDegree = (nonzero_points_finite l C).toFinset.card := by
  rw [polynomial_erase_product.polynomial_product_formula]
  refine ⟨monic_prod_of_monic _ _ fun T _ => monic_X_sub_C _, ?_⟩
  rw [natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
  simp

theorem product_poly_degree_bound (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (T : (augmented_label l).toAffine.Point) :
    (discr_abs_ge_one l C T).natDegree ≤ (nonzero_points_finite l C).toFinset.card ∧
      (poly_g_nonvanishing l C T).natDegree ≤ (nonzero_points_finite l C).toFinset.card := by
  constructor
  · rw [discr_abs_ge_one, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact Finset.card_erase_le
  · rw [poly_g_nonvanishing, natDegree_prod_of_monic _ _ fun T _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_erase_le).trans Finset.card_erase_le

theorem modified_polynomial_monic_degree (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    (sum_of_coefficients l C).Monic ∧ (sum_of_coefficients l C).natDegree = (nonzero_points_finite l C).toFinset.card + 1 := by
  obtain ⟨hm, hd⟩ := division_polynomial_monic l C
  have hlead : ((X - Polynomial.C (second_projection_is_family l C 0)) * dense_predicate l C).Monic := (monic_X_sub_C _).mul hm
  have h_log_nonneg_17 : ((X - Polynomial.C (second_projection_is_family l C 0)) * dense_predicate l C).natDegree =
      (nonzero_points_finite l C).toFinset.card + 1 := by
    rw [(monic_X_sub_C _).natDegree_mul hm, natDegree_X_sub_C, hd, add_comm]
  have hs : (∑ T ∈ (nonzero_points_finite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) * discr_abs_ge_one l C T +
        Polynomial.C (2 * (f l).eval (witt_index_inr_inr_inr_inl T)) * poly_g_nonvanishing l C T)).natDegree ≤
        (nonzero_points_finite l C).toFinset.card := by
    apply natDegree_sum_le_of_forall_le
    intro T _
    obtain ⟨h1, h2⟩ := product_poly_degree_bound l C T
    exact natDegree_add_le_of_degree_le ((natDegree_C_mul_le _ _).trans h1)
      ((natDegree_C_mul_le _ _).trans h2)
  have hlt : (∑ T ∈ (nonzero_points_finite l C).toFinset,
      (Polynomial.C ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) * discr_abs_ge_one l C T +
        Polynomial.C (2 * (f l).eval (witt_index_inr_inr_inr_inl T)) * poly_g_nonvanishing l C T)).degree <
        ((X - Polynomial.C (second_projection_is_family l C 0)) * dense_predicate l C).degree := by
    apply degree_lt_degree
    rw [h_log_nonneg_17]; omega
  refine ⟨hlead.add_of_left hlt, ?_⟩
  rw [sum_of_coefficients, natDegree_add_eq_left_of_degree_lt hlt, h_log_nonneg_17]

theorem base_polynomial_eval_product (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (a : product_finite_type) :
    (dense_predicate l C).eval a = ∏ T ∈ (nonzero_points_finite l C).toFinset, (a - witt_index_inr_inr_inr_inl T) := by
  rw [polynomial_erase_product.polynomial_product_formula, eval_prod]
  simp

theorem derivative_evaluation_identity_polynomial_erase_product (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (a : product_finite_type)
    (T : (augmented_label l).toAffine.Point) (hT : T ∈ (nonzero_points_finite l C).toFinset) (hu : a - witt_index_inr_inr_inr_inl T ≠ 0) :
    (Polynomial.C ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) * discr_abs_ge_one l C T +
        Polynomial.C (2 * (f l).eval (witt_index_inr_inr_inr_inl T)) * poly_g_nonvanishing l C T).eval a =
      (dense_predicate l C).eval a * ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) +
        2 * (f l).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) ^ 2) ∧
    (derivative (Polynomial.C ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) * discr_abs_ge_one l C T +
        Polynomial.C (2 * (f l).eval (witt_index_inr_inr_inr_inl T)) * poly_g_nonvanishing l C T)).eval a =
      (derivative (dense_predicate l C)).eval a * ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) +
        2 * (f l).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) ^ 2) +
      (dense_predicate l C).eval a * (-((derivative (f l)).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) ^ 2) -
        4 * (f l).eval (witt_index_inr_inr_inr_inl T) / (a - witt_index_inr_inr_inr_inl T) ^ 3) := by
  have e1 := linear_factor_times_erase_product l C T hT
  have h1 := congrArg (eval a) e1
  have h2 := congrArg (fun p => (derivative p).eval a) e1
  simp only [eval_mul, eval_sub, eval_X, eval_C, derivative_mul, derivative_sub, derivative_X,
    derivative_C, eval_add, sub_zero, one_mul] at h1 h2
  have im_lower_bound_relaxation : ((a - witt_index_inr_inr_inr_inl T) ^ 2 * (poly_g_nonvanishing l C T).eval a = (dense_predicate l C).eval a ∧
      2 * (a - witt_index_inr_inr_inr_inl T) * (poly_g_nonvanishing l C T).eval a + (a - witt_index_inr_inr_inr_inl T) ^ 2 * (derivative (poly_g_nonvanishing l C T)).eval a =
        (derivative (dense_predicate l C)).eval a) ∨ (f l).eval (witt_index_inr_inr_inr_inl T) = 0 := by
    by_cases hn : -T = T
    · exact Or.inr (eval_zero_at_self_negation_point l T hn)
    · left
      have e2 := squared_factor_times_erase_product l C T hT hn
      have h3 := congrArg (eval a) e2
      have h4 := congrArg (fun p => (derivative p).eval a) e2
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h3
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, mul_one,
        Nat.cast_ofNat] at h4
      refine ⟨h3, ?_⟩
      linear_combination h4
  obtain ⟨r1, r2⟩ := algebraic_identity_d_e _ _ _ _ _ _ _ ((derivative (f l)).eval (witt_index_inr_inr_inr_inl T)) ((f l).eval (witt_index_inr_inr_inr_inl T)) hu
    h1 h2 im_lower_bound_relaxation
  refine ⟨?_, ?_⟩
  · simp only [eval_add, eval_mul, eval_C]
    linear_combination r1
  · simp only [derivative_add, derivative_mul, derivative_C, zero_mul, zero_add, eval_add, eval_mul,
      eval_C]
    linear_combination r2

theorem polynomial_eval_and_derivative_factorization (l : product_finite_type) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] (a : product_finite_type)
    (ha : ∀ T ∈ (nonzero_points_finite l C).toFinset, a - witt_index_inr_inr_inr_inl T ≠ 0) :
    (sum_of_coefficients l C).eval a = (dense_predicate l C).eval a * (second_projection_is_family l C a - second_projection_is_family l C 0) ∧
      (derivative (sum_of_coefficients l C)).eval a =
        (derivative (dense_predicate l C)).eval a * (second_projection_is_family l C a - second_projection_is_family l C 0) + (dense_predicate l C).eval a * central_element l C a := by
  have key := fun T hT => derivative_evaluation_identity_polynomial_erase_product l C a T hT (ha T hT)
  constructor
  · rw [sum_of_coefficients, eval_add, eval_finsetSum, Finset.sum_congr rfl (fun T hT => (key T hT).1),
      ← Finset.mul_sum]
    simp only [eval_mul, eval_sub, eval_X, eval_C, second_projection_is_family]
    ring
  · rw [sum_of_coefficients, derivative_add, derivative_sum, eval_add, eval_finsetSum,
      Finset.sum_congr rfl (fun T hT => (key T hT).2), Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, second_projection_is_family, central_element, sub_zero, one_mul]
    ring

theorem negation_is_self (l : product_finite_type) (hl : l ≠ 0) : -origin_point l hl = origin_point l hl := by
  rw [origin_point, Point.neg_some, Point.some.injEq, x_coordinate_identities.neg_y_formula]
  simp

theorem valuation_negation_polynomial_erase_product (l : product_finite_type) (P : (augmented_label l).toAffine.Point) : V.point_y_coordinate (-P) = -V.point_y_coordinate P := by
  rcases P with _ | ⟨x, y, h⟩
  · show V.point_y_coordinate (-(0 : (augmented_label l).toAffine.Point)) = -V.point_y_coordinate (0 : (augmented_label l).toAffine.Point)
    rw [neg_zero]
    show (0 : product_finite_type) = -0
    simp
  · rw [Point.neg_some]
    simp [V.point_y_coordinate, augmented_label]

theorem zero_valuation_implies_self_negation (l : product_finite_type) (P : (augmented_label l).toAffine.Point) (h : V.point_y_coordinate P = 0) : -P = P := by
  rcases P with _ | ⟨x, y, hh⟩
  · rfl
  · simp only [V.point_y_coordinate] at h
    subst h
    rw [Point.neg_some, Point.some.injEq, x_coordinate_identities.neg_y_formula]
    simp

theorem equal_norm_implies_equal_or_neg (l : product_finite_type) (P Q : (augmented_label l).toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : witt_index_inr_inr_inr_inl P = witt_index_inr_inr_inr_inl Q) : P = Q ∨ P = -Q := by
  rcases P with _ | ⟨x1, parameter_y_at_least_one, h1⟩
  · exact absurd rfl hP
  rcases Q with _ | ⟨C0prime_lower_bound, y2, h2⟩
  · exact absurd rfl hQ
  simp only [witt_index_inr_inr_inr_inl] at h
  subst h
  rcases Y_eq_of_X_eq h1.1 h2.1 rfl with rfl | rfl
  · left; rfl
  · right; rw [Point.neg_some]

theorem torsion_x_coord_algebra_map (l : product_finite_type) (P : (augmented_label l).toAffine.Point) : witt_index_inr_inr_inr_inl (V.span_2 l product_finite_type P) = witt_index_inr_inr_inr_inl P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem valuation_preserved_under_map_polynomial_erase_product (l : product_finite_type) (P : (augmented_label l).toAffine.Point) : V.point_y_coordinate (V.span_2 l product_finite_type P) = V.point_y_coordinate P := by
  rcases P with _ | ⟨x, y, h⟩ <;> rfl

theorem map_is_injective_polynomial_erase_product (l : product_finite_type) : Function.Injective (V.span_2 l product_finite_type) := Point.map_injective _

theorem sum_valuation_shifted_by_torsion (l : product_finite_type) (hl : l ≠ 0) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C] :
    ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), V.point_y_coordinate (origin_point l hl + T) = 0 := by
  have hb : Set.BijOn (fun T : (augmented_label l).toAffine.Point => -T) (C : Set _) (C : Set _) :=
    ⟨fun T hT => C.neg_mem hT, fun a _ b _ h => neg_injective h,
      fun T hT => ⟨-T, C.neg_mem hT, neg_neg T⟩⟩
  have e := finsum_mem_eq_of_bijOn (f := fun T => V.point_y_coordinate (origin_point l hl + -T))
    (g := fun T => V.point_y_coordinate (origin_point l hl + T)) _ hb (fun T _ => rfl)
  have h2 : ∀ T, V.point_y_coordinate (origin_point l hl + -T) = -V.point_y_coordinate (origin_point l hl + T) := fun T => by
    rw [← valuation_negation_polynomial_erase_product, neg_add, negation_is_self]
  simp only [h2] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _),
    finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), Finset.sum_neg_distrib] at e
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
  have e' : (2 : product_finite_type) * ∑ T ∈ (Set.toFinite (C : Set (augmented_label l).toAffine.Point)).toFinset,
      V.point_y_coordinate (origin_point l hl + T) = 0 := by linear_combination -e
  exact (mul_eq_zero.mp e').resolve_left two_ne_zero

theorem algebra_map_self_is_id (x : product_finite_type) : algebraMap product_finite_type product_finite_type x = x := rfl

theorem shifted_point_norm_and_sum_identity (l : product_finite_type) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (augmented_label l).toAffine.Point) [Finite C]
    (he : origin_point l hl ∉ C) (U : (augmented_label l).toAffine.Point) (hU : U ∈ C) :
    (∀ T ∈ (nonzero_points_finite l C).toFinset, witt_index_inr_inr_inr_inl (origin_point l hl + U) - witt_index_inr_inr_inr_inl T ≠ 0) ∧
      second_projection_is_family l C (witt_index_inr_inr_inr_inl (origin_point l hl + U)) =
        ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), witt_index_inr_inr_inr_inl (origin_point l hl + T) -
          ∑ T ∈ (nonzero_points_finite l C).toFinset, witt_index_inr_inr_inr_inl T ∧
      (-U ≠ U → central_element l C (witt_index_inr_inr_inr_inl (origin_point l hl + U)) = 0) := by
  have hSC : ∀ T ∈ C, V.span_2 l product_finite_type (origin_point l hl + U) ≠ V.span_2 l product_finite_type T := by
    intro T hT h
    apply he
    have h' := map_is_injective_polynomial_erase_product l h
    have : origin_point l hl = T - U := by rw [← h']; abel
    rw [this]
    exact C.sub_mem hT hU
  obtain ⟨-, key⟩ := point_sum_identities l C _ hSC
  have ha : ∀ T ∈ (nonzero_points_finite l C).toFinset, witt_index_inr_inr_inr_inl (origin_point l hl + U) - witt_index_inr_inr_inr_inl T ≠ 0 := by
    intro T hT
    have := (key T hT).1
    simpa only [torsion_x_coord_algebra_map, algebra_map_self_is_id] using this
  have hrep := partial_fraction_expansion l C (witt_index_inr_inr_inr_inl (V.span_2 l product_finite_type (origin_point l hl + U))) (fun T hT => (key T hT).1)
  have ev := hrep.eval_homogeneous
  have hx := rational_function_eval_formula l hl h1 C _ hSC
  have hy := V.derivative_summation_identity_main product_finite_type l hl h1 C product_finite_type _ hSC
  have tr : ∀ {M : Type} [AddCommMonoid M] (g : (augmented_label l).toAffine.Point → M),
      ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), g (origin_point l hl + U + T) =
        ∑ᶠ T ∈ (C : Set (augmented_label l).toAffine.Point), g (origin_point l hl + T) := by
    intro M _ g
    have := finsum_subgroup_translation_invariant l C U hU (fun P => g (origin_point l hl + P))
    simpa [add_assoc] using this
  have h_exists_bound : ∀ T, V.span_2 l product_finite_type (origin_point l hl + U) + V.span_2 l product_finite_type T = V.span_2 l product_finite_type (origin_point l hl + U + T) :=
    fun T => (map_add _ _ _).symm
  simp only [h_exists_bound, torsion_x_coord_algebra_map, valuation_preserved_under_map_polynomial_erase_product, algebra_map_self_is_id] at ev hx hy
  rw [tr (fun P => witt_index_inr_inr_inr_inl P)] at hx
  rw [tr (fun P => V.point_y_coordinate P), sum_valuation_shifted_by_torsion] at hy
  refine ⟨ha, ?_, ?_⟩
  · rw [← hx, ev.1, second_projection_is_family]
  · intro hn
    have hy0 : V.point_y_coordinate (origin_point l hl + U) ≠ 0 := by
      intro h0
      apply hn
      have := zero_valuation_implies_self_negation l _ h0
      rw [neg_add, negation_is_self] at this
      exact add_left_cancel this
    rw [ev.2] at hy
    have := (mul_eq_zero.mp hy).resolve_left hy0
    rw [← this, central_element]

theorem product_identity_at_zero (l : product_finite_type) (hl : l ≠ 0) (h1 : l ≠ 1) (C : AddSubgroup (augmented_label l).toAffine.Point)
    [Finite C] (he : origin_point l hl ∉ C) :
    (∀ T ∈ (nonzero_points_finite l C).toFinset, 0 - witt_index_inr_inr_inr_inl T ≠ 0) ∧
    central_element l C 0 * ∏ T ∈ (nonzero_points_finite l C).toFinset, (0 - witt_index_inr_inr_inr_inl T) =
      ∏ T ∈ (nonzero_points_finite l C).toFinset, (0 - witt_index_inr_inr_inr_inl (origin_point l hl + T)) := by
  set main_construction_polynomial_degree_height_tower := (Set.toFinite (C : Set (augmented_label l).toAffine.Point)).toFinset with h_degree_height_tower
  have hCf : ∀ U, U ∈ main_construction_polynomial_degree_height_tower ↔ U ∈ C := by simp [main_construction_polynomial_degree_height_tower]
  have hCs : main_construction_polynomial_degree_height_tower.erase 0 = (nonzero_points_finite l C).toFinset := by
    ext T
    rw [Finset.mem_erase, hCf, mem_nonzero_finset_iff, and_comm]
  have hx0 : witt_index_inr_inr_inr_inl (origin_point l hl + 0) = 0 := by rw [add_zero]; rfl
  obtain ⟨ha0, cons_le_sum_pairs, -⟩ := shifted_point_norm_and_sum_identity l hl h1 C he 0 C.zero_mem
  rw [hx0] at ha0 cons_le_sum_pairs
  obtain ⟨h_nat_degree_bound_3, total_coeff_degree⟩ := modified_polynomial_monic_degree l C
  have hpn0 : sum_of_coefficients l C ≠ 0 := h_nat_degree_bound_3.ne_zero
  set g : (augmented_label l).toAffine.Point → product_finite_type := fun U => witt_index_inr_inr_inr_inl (origin_point l hl + U) with hg
  have h_measure_bound : ∀ U ∈ C, origin_point l hl + U ≠ 0 := by
    intro U hU h
    apply he
    rw [eq_neg_of_add_eq_zero_left h]
    exact C.neg_mem hU
  have hle : main_construction_polynomial_degree_height_tower.val.map g ≤ (sum_of_coefficients l C).roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [count_roots, Multiset.count_map]
    by_cases hex : ∃ upper_sub ∈ C, a = g upper_sub
    · obtain ⟨upper_sub, h_bound_54, rfl⟩ := hex
      obtain ⟨haU, hvU, h_intro_96⟩ := shifted_point_norm_and_sum_identity l hl h1 C he upper_sub h_bound_54
      have hpe := polynomial_eval_and_derivative_factorization l C (g upper_sub) haU
      have bounded_integral_power_and_root : (sum_of_coefficients l C).IsRoot (g upper_sub) := by
        rw [IsRoot, hpe.1, hg]
        simp only
        rw [hvU, ← cons_le_sum_pairs, sub_self, mul_zero]
      have hsub : main_construction_polynomial_degree_height_tower.filter (fun U => g upper_sub = g U) ⊆ {upper_sub, -upper_sub} := by
        intro U hU
        rw [Finset.mem_filter, hCf] at hU
        rw [Finset.mem_insert, Finset.mem_singleton]
        rcases equal_norm_implies_equal_or_neg l _ _ (h_measure_bound U hU.1) (h_measure_bound upper_sub h_bound_54) hU.2.symm with h | h
        · exact Or.inl (add_left_cancel h)
        · rw [neg_add, negation_is_self] at h
          exact Or.inr (add_left_cancel h)
      have hc : (Multiset.filter (fun U => g upper_sub = g U) main_construction_polynomial_degree_height_tower.val).card ≤ ({upper_sub, -upper_sub} : Finset _).card :=
        Finset.card_le_card hsub
      by_cases hn : -upper_sub = upper_sub
      · rw [hn, Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.card_singleton] at hc
        exact hc.trans ((rootMultiplicity_pos hpn0).mpr bounded_integral_power_and_root)
      · rw [Finset.card_pair (fun h => hn h.symm)] at hc
        have fderiv_of_smooth_map_differentiable : (derivative (sum_of_coefficients l C)).IsRoot (g upper_sub) := by
          rw [IsRoot, hpe.2, hg]
          simp only
          rw [hvU, ← cons_le_sum_pairs, sub_self, mul_zero, h_intro_96 hn, mul_zero, add_zero]
        exact hc.trans ((one_lt_rootMultiplicity_iff_isRoot hpn0).mpr ⟨bounded_integral_power_and_root, fderiv_of_smooth_map_differentiable⟩)
    · have : Multiset.filter (fun U => a = g U) main_construction_polynomial_degree_height_tower.val = 0 := by
        rw [Multiset.filter_eq_nil]
        intro U hU h
        exact hex ⟨U, (hCf U).mp hU, h⟩
      rw [this]
      exact Nat.zero_le _
  have zero_in_tower : (0 : (augmented_label l).toAffine.Point) ∈ main_construction_polynomial_degree_height_tower := (hCf 0).mpr C.zero_mem
  have h_poly_degree_height : main_construction_polynomial_degree_height_tower.card = (nonzero_points_finite l C).toFinset.card + 1 := by
    rw [← hCs, Finset.card_erase_of_mem zero_in_tower]
    have := Finset.card_pos.mpr ⟨0, zero_in_tower⟩
    omega
  have hroots : main_construction_polynomial_degree_height_tower.val.map g = (sum_of_coefficients l C).roots :=
    Multiset.eq_of_le_of_card_le hle
      (by rw [Multiset.card_map, Finset.card_val, h_poly_degree_height, ← total_coeff_degree]; exact card_roots' _)
  have hfac := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_nat_degree_bound_3
    (by rw [← hroots, Multiset.card_map, Finset.card_val, h_poly_degree_height, total_coeff_degree])
  rw [← hroots, Multiset.map_map] at hfac
  have H_product_rule : (Multiset.map ((fun a => X - Polynomial.C a) ∘ g) main_construction_polynomial_degree_height_tower.val).prod =
      X * ∏ T ∈ (nonzero_points_finite l C).toFinset, (X - Polynomial.C (g T)) := by
    change ∏ U ∈ main_construction_polynomial_degree_height_tower, (X - Polynomial.C (g U)) = _
    rw [← Finset.mul_prod_erase main_construction_polynomial_degree_height_tower (fun U => X - Polynomial.C (g U)) zero_in_tower, hCs]
    simp only [hg, hx0, map_zero, sub_zero]
  refine ⟨ha0, ?_⟩
  have hd := (polynomial_eval_and_derivative_factorization l C 0 ha0).2
  rw [← hfac, H_product_rule, sub_self, mul_zero, zero_add, base_polynomial_eval_product] at hd
  simp only [derivative_mul, derivative_X, one_mul, eval_add, eval_mul, eval_X, zero_mul, add_zero,
    eval_prod, eval_sub, eval_C] at hd
  rw [mul_comm, ← hd]

end

end elliptic_torsion_conjecture.C.polynomial_erase_product

namespace elliptic_torsion_conjecture.C

open Polynomial elliptic_torsion_conjecture.V.ratfunc_eval_subgroup elliptic_torsion_conjecture.C.polynomial_erase_product

theorem explicit_formula_for_weierstrass_p_torsion_valuation_bounds_3 : explicit_formula_for_weierstrass_p_torsion_valuation_bounds_2 := by
  intro product_finite_type _ _ _ l hl h1 C _ he
  obtain ⟨ha0, hm⟩ := product_identity_at_zero l hl h1 C he
  have kernel_nonzero : ∀ T ∈ (nonzero_points_finite l C).toFinset, witt_index_inr_inr_inr_inl T ≠ 0 := fun T hT h =>
    ha0 T hT (by rw [h, sub_zero])
  have h_nonzero_points_sum : ∀ T ∈ (nonzero_points_finite l C).toFinset, witt_index_inr_inr_inr_inl (T + origin_point l hl) = l / witt_index_inr_inr_inr_inl T := by
    intro T hT
    rw [mem_nonzero_finset_iff] at hT
    exact two_torsion_translation_formula_torsion_valuation_bounds_3 product_finite_type l hl h1 T hT.2 (fun h => he (h ▸ hT.1))
  have hD : ∏ T ∈ (nonzero_points_finite l C).toFinset, (0 - witt_index_inr_inr_inr_inl T) ≠ 0 := Finset.prod_ne_zero_iff.mpr ha0
  have hw : central_element l C 0 = ∏ T ∈ (nonzero_points_finite l C).toFinset, (l / witt_index_inr_inr_inr_inl T ^ 2) := by
    rw [eq_div_of_mul_eq hD hm, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun T hT => ?_
    rw [add_comm, h_nonzero_points_sum T hT]
    have := kernel_nonzero T hT
    field_simp
    ring
  rw [polynomial_erase_product.valuation_of_conductor_formula, ← hw, central_element, finsum_mem_eq_finite_toFinset_sum _ (nonzero_points_finite l C), nonzero_points_card_eq]
  have key : ∀ T ∈ (nonzero_points_finite l C).toFinset,
      l * (-((derivative (f l)).eval (witt_index_inr_inr_inr_inl T) / (0 - witt_index_inr_inr_inr_inl T) ^ 2) - 4 * (f l).eval (witt_index_inr_inr_inr_inl T) / (0 - witt_index_inr_inr_inr_inl T) ^ 3) =
        l + (2 * a_le_t_minus_invR_times_J_t_eq_one l * witt_index_inr_inr_inr_inl (T + origin_point l hl) + 3 * witt_index_inr_inr_inr_inl (T + origin_point l hl) ^ 2) := by
    intro T hT
    rw [h_nonzero_points_sum T hT, f_eval, derivative_f_eval, a_le_t_minus_invR_times_J_t_eq_one]
    have := kernel_nonzero T hT
    field_simp
    ring
  rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul]
  push_cast
  ring

end elliptic_torsion_conjecture.C
