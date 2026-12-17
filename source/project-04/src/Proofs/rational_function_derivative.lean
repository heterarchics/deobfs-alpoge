import Mathlib
import Proofs.isogeny_rational_function_weierstrass
import Proofs.rational_function_eval

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.V.rational_function_torsion

open Polynomial

noncomputable section

section polynomial_data_structure

variable {product_finite_type : Type} [Field product_finite_type]

local notation "alg" => algebraMap product_finite_type[X] (RatFunc product_finite_type)

theorem rat_func_div_mul_eq (p q : product_finite_type[X]) (hq : q ≠ 0) :
    (alg p / alg q).num * q = p * (alg p / alg q).denom := by
  have h := RatFunc.num_div_denom (alg p / alg q)
  rw [div_eq_div_iff (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _))
    (RatFunc.algebraMap_ne_zero hq)] at h
  rw [← map_mul, ← map_mul] at h
  exact IsFractionRing.injective product_finite_type[X] (RatFunc product_finite_type) h

theorem rat_func_derivative_quotient_rule_rational_function_torsion (p q : product_finite_type[X]) (hq : q ≠ 0) :
    elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (alg p / alg q) = alg (derivative p * q - p * derivative q) / (alg q) ^ 2 := by
  set z := alg p / alg q
  have h1 := rat_func_div_mul_eq p q hq
  have h2 := congrArg derivative h1
  simp only [derivative_mul] at h2
  have hd : z.denom ≠ 0 := RatFunc.denom_ne_zero _
  unfold elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture
  rw [div_eq_div_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hd))
    (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hq))]
  simp only [← map_pow, ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h2 - (derivative z.denom * q + z.denom * derivative q) * h1

theorem rep (z : RatFunc product_finite_type) : z = alg z.num / alg z.denom := (RatFunc.num_div_denom z).symm

theorem rat_func_derivative_additive (x y : RatFunc product_finite_type) :
    elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (x + y) = elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture x + elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture y := by
  have hx := RatFunc.denom_ne_zero x
  have hy := RatFunc.denom_ne_zero y
  have e : x + y = alg (x.num * y.denom + y.num * x.denom) / alg (x.denom * y.denom) := by
    conv_lhs => rw [rep x, rep y]
    rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero hx) (RatFunc.algebraMap_ne_zero hy)]
    simp only [map_add, map_mul]
    ring
  have ex : elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture x = elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (alg x.num / alg x.denom) := by rw [← rep x]
  have eval_mv_poly_map : elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture y = elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (alg y.num / alg y.denom) := by rw [← rep y]
  rw [e, ex, eval_mv_poly_map, rat_func_derivative_quotient_rule_rational_function_torsion _ _ hx, rat_func_derivative_quotient_rule_rational_function_torsion _ _ hy, rat_func_derivative_quotient_rule_rational_function_torsion _ _ (mul_ne_zero hx hy)]
  have hx' := RatFunc.algebraMap_ne_zero hx
  have hy' := RatFunc.algebraMap_ne_zero hy
  simp only [derivative_mul, derivative_add, map_add, map_mul, map_sub]
  field_simp
  ring

theorem rat_func_derivative_zero : elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (0 : RatFunc product_finite_type) = 0 := by
  simp [elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture]

def rat_func_derivative_add_monoid_hom : RatFunc product_finite_type →+ RatFunc product_finite_type where
  toFun := elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture
  map_zero' := rat_func_derivative_zero
  map_add' := rat_func_derivative_additive

theorem rat_func_eval_quotient {L : Type} [Field L] (φ : product_finite_type →+* L) (s : L) (r : RatFunc product_finite_type) (p q : product_finite_type[X])
    (hr : r * alg q = alg p) (hs : q.eval₂ φ s ≠ 0) :
    RatFunc.eval φ s r = p.eval₂ φ s / q.eval₂ φ s := by
  have hq : q ≠ 0 := by rintro rfl; simp at hs
  have hr' : r = alg p / alg q := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero hq)]; exact hr
  have hdvd : r.denom ∣ q := (RatFunc.denom_dvd hq).mpr ⟨p, hr'⟩
  have hds : r.denom.eval₂ φ s ≠ 0 := fun h0 =>
    hs (Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero φ s hdvd h0)
  have h1 : r.num * q = p * r.denom := by rw [hr']; exact rat_func_div_mul_eq p q hq
  unfold RatFunc.eval
  rw [div_eq_div_iff hds hs, ← eval₂_mul, ← eval₂_mul, h1]

end polynomial_data_structure

section isometry_condition_complex_torus_lattice

variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type]

local notation "alg" => algebraMap product_finite_type[X] (RatFunc product_finite_type)
local notation "linear_independent_integral_vanishing" => algebraMap product_finite_type (RatFunc product_finite_type)

variable (l : product_finite_type) (C : AddSubgroup (elliptic_torsion_conjecture.augmented_label l).toAffine.Point) [Finite C]

theorem rat_func_finite_dimensional : (elliptic_torsion_conjecture.nonzero_points_set l C).Finite := (Set.toFinite (C : Set (elliptic_torsion_conjecture.augmented_label l).toAffine.Point)).sdiff

def adjoin_degree_subfield : Finset (elliptic_torsion_conjecture.augmented_label l).toAffine.Point := (rat_func_finite_dimensional l C).toFinset

theorem mem_torsion_finset_iff {T : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point} : T ∈ adjoin_degree_subfield l C ↔ T ∈ elliptic_torsion_conjecture.nonzero_points_set l C := by
  simp [adjoin_degree_subfield]

theorem polynomial_product_from_coset_rep : elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C = ∏ T ∈ adjoin_degree_subfield l C, (X - Polynomial.C (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) := by
  unfold elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture adjoin_degree_subfield
  exact finprod_mem_eq_finite_toFinset_prod _ (rat_func_finite_dimensional l C)

theorem division_polynomial_nonzero : elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ≠ 0 := by
  rw [polynomial_product_from_coset_rep]
  exact Finset.prod_ne_zero_iff.mpr fun T _ => X_sub_C_ne_zero _

theorem division_polynomial_eval {L : Type} [Field L] (φ : product_finite_type →+* L) (s : L) :
    (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C).eval₂ φ s = ∏ T ∈ adjoin_degree_subfield l C, (s - φ (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) := by
  rw [polynomial_product_from_coset_rep, eval₂_finsetProd]
  simp

def term (T : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point) : RatFunc product_finite_type :=
  linear_independent_integral_vanishing ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (RatFunc.X - linear_independent_integral_vanishing (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) +
    2 * linear_independent_integral_vanishing ((elliptic_torsion_conjecture.f l).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (RatFunc.X - linear_independent_integral_vanishing (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ^ 2

theorem log_deriv_decomposition_theorem : elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C = RatFunc.X + ∑ T ∈ adjoin_degree_subfield l C, term l T := by
  unfold elliptic_torsion_conjecture.V.division_polynomial_partial_fractions adjoin_degree_subfield
  rw [finsum_mem_eq_finite_toFinset_sum _ (rat_func_finite_dimensional l C)]
  rfl

theorem linear_factor_as_alg (c : product_finite_type) : RatFunc.X - linear_independent_integral_vanishing c = alg (X - Polynomial.C c) := by
  simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem linear_factor_ne_zero (c : product_finite_type) : RatFunc.X - linear_independent_integral_vanishing c ≠ 0 := by
  rw [linear_factor_as_alg]; exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero c)

theorem derivative_of_partial_fraction_sum (a b c : product_finite_type) :
    elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (linear_independent_integral_vanishing a / (RatFunc.X - linear_independent_integral_vanishing c) + 2 * linear_independent_integral_vanishing b / (RatFunc.X - linear_independent_integral_vanishing c) ^ 2) =
      -(linear_independent_integral_vanishing a / (RatFunc.X - linear_independent_integral_vanishing c) ^ 2 + 4 * linear_independent_integral_vanishing b / (RatFunc.X - linear_independent_integral_vanishing c) ^ 3) := by
  have hq : (X - Polynomial.C c) ^ 2 ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero c)
  have h0 : RatFunc.X - RatFunc.C c ≠ 0 := by
    have := linear_factor_ne_zero (product_finite_type := product_finite_type) c; simpa using this
  have e : linear_independent_integral_vanishing a / (RatFunc.X - linear_independent_integral_vanishing c) + 2 * linear_independent_integral_vanishing b / (RatFunc.X - linear_independent_integral_vanishing c) ^ 2 =
      alg (Polynomial.C a * (X - Polynomial.C c) + 2 * Polynomial.C b) /
        alg ((X - Polynomial.C c) ^ 2) := by
    simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
      RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
    field_simp
  rw [e, rat_func_derivative_quotient_rule_rational_function_torsion _ _ hq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_sub, derivative_X,
    derivative_pow, derivative_ofNat, map_zero, map_one, map_add, map_mul, map_sub, map_pow, map_natCast, map_ofNat,
    RatFunc.algebraMap_C, RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
  field_simp
  ring

theorem derivative_of_log_deriv : elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C) = 1 - ∑ T ∈ adjoin_degree_subfield l C,
    (linear_independent_integral_vanishing ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (RatFunc.X - linear_independent_integral_vanishing (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ^ 2 +
      4 * linear_independent_integral_vanishing ((elliptic_torsion_conjecture.f l).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (RatFunc.X - linear_independent_integral_vanishing (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ^ 3) := by
  have h := map_sum (rat_func_derivative_add_monoid_hom (product_finite_type := product_finite_type)) (term l) (adjoin_degree_subfield l C)
  have hX : elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (RatFunc.X : RatFunc product_finite_type) = 1 := by
    rw [← RatFunc.algebraMap_X, elliptic_torsion_conjecture.derivative_commutes_with_ratfunc_map]; simp
  rw [log_deriv_decomposition_theorem, rat_func_derivative_additive, hX]
  change 1 + rat_func_derivative_add_monoid_hom (∑ T ∈ adjoin_degree_subfield l C, term l T) = _
  rw [h, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  exact derivative_of_partial_fraction_sum _ _ _

theorem exists_polynomial_identity : ∃ N : product_finite_type[X], elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C * alg (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) = alg N := by
  rw [log_deriv_decomposition_theorem, add_mul]
  have hsum : ∃ p : product_finite_type[X], (∑ T ∈ adjoin_degree_subfield l C, term l T) * alg (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) = alg p := by
    refine Finset.sum_induction _ (fun r => ∃ p : product_finite_type[X], r * alg (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) = alg p)
      ?_ ?_ ?_
    · rintro r1 r2 ⟨p1, h1⟩ ⟨p2, h2⟩
      exact ⟨p1 + p2, by rw [add_mul, h1, h2, map_add]⟩
    · exact ⟨0, by simp⟩
    · intro T hT
      obtain ⟨q, hq⟩ : (X - Polynomial.C (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ∣ elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C := by
        rw [polynomial_product_from_coset_rep]; exact Finset.dvd_prod_of_mem _ hT
      refine ⟨Polynomial.C ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) * (X - Polynomial.C (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) * q ^ 2
        + 2 * Polynomial.C ((elliptic_torsion_conjecture.f l).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) * q ^ 2, ?_⟩
      have h0 : RatFunc.X - RatFunc.C (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T) ≠ 0 := by
        have := linear_factor_ne_zero (product_finite_type := product_finite_type) (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T); simpa using this
      rw [hq, term]
      simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C]
      field_simp
  obtain ⟨p, hp⟩ := hsum
  refine ⟨X * elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2 + p, ?_⟩
  rw [hp, map_add, map_mul, RatFunc.algebraMap_X]

def cubic_rational_function_identity : RatFunc product_finite_type :=
  alg (elliptic_torsion_conjecture.f l) * elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C) ^ 2 - aeval (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C) (elliptic_torsion_conjecture.g l C)

theorem polynomial_g_eval_formula {L : Type} [Field L] (φ : product_finite_type →+* L) (z : L) :
    (elliptic_torsion_conjecture.g l C).eval₂ φ z = z ^ 3 + φ (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) * z ^ 2 + φ (l - 5 * elliptic_torsion_conjecture.sum_deriv_f_eval l C) * z +
      φ (-4 * elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l * elliptic_torsion_conjecture.sum_deriv_f_eval l C - 7 * elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) := by
  simp [elliptic_torsion_conjecture.g]

theorem aeval_g_formula (z : RatFunc product_finite_type) :
    aeval z (elliptic_torsion_conjecture.g l C) = z ^ 3 + linear_independent_integral_vanishing (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) * z ^ 2 + linear_independent_integral_vanishing (l - 5 * elliptic_torsion_conjecture.sum_deriv_f_eval l C) * z +
      linear_independent_integral_vanishing (-4 * elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l * elliptic_torsion_conjecture.sum_deriv_f_eval l C - 7 * elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) := by
  simp [elliptic_torsion_conjecture.g]

def wronskian_rational_function_torsion (N E : product_finite_type[X]) : product_finite_type[X] := derivative N * E - N * derivative E

def elliptic_curve_polynomial_rational_function_torsion (N E : product_finite_type[X]) : product_finite_type[X] :=
  elliptic_torsion_conjecture.f l * wronskian_rational_function_torsion N E ^ 2 -
    (N ^ 3 + Polynomial.C (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) * N ^ 2 * E + Polynomial.C (l - 5 * elliptic_torsion_conjecture.sum_deriv_f_eval l C) * N * E ^ 2 +
      Polynomial.C (-4 * elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l * elliptic_torsion_conjecture.sum_deriv_f_eval l C - 7 * elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) * E ^ 3) * E

theorem existence_of_torsion_point : ∃ N : product_finite_type[X],
    elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C * alg (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) = alg N ∧
    elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C) * alg ((elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) ^ 2) = alg (wronskian_rational_function_torsion N (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2)) ∧
    cubic_rational_function_identity l C * alg ((elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) ^ 4) = alg (elliptic_curve_polynomial_rational_function_torsion l C N (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2)) := by
  obtain ⟨N, hN⟩ := exists_polynomial_identity l C
  have h_e_eq_zero : elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2 ≠ 0 := pow_ne_zero _ (division_polynomial_nonzero l C)
  generalize elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2 = E at hN h_e_eq_zero ⊢
  have h_split_degree_zero : alg E ≠ 0 := RatFunc.algebraMap_ne_zero h_e_eq_zero
  have hX : elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C = alg N / alg E := by rw [eq_div_iff h_split_degree_zero]; exact hN
  have h_deriv_continuous_2 : elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C) = alg (wronskian_rational_function_torsion N E) / (alg E) ^ 2 := by
    rw [hX, rat_func_derivative_quotient_rule_rational_function_torsion _ _ h_e_eq_zero]; rfl
  refine ⟨N, hN, ?_, ?_⟩
  · rw [h_deriv_continuous_2, (algebraMap product_finite_type[X] (RatFunc product_finite_type)).map_pow]; field_simp
  · rw [cubic_rational_function_identity, aeval_g_formula, h_deriv_continuous_2, hX, elliptic_curve_polynomial_rational_function_torsion]
    simp only [RingHom.map_pow, RingHom.map_mul, RingHom.map_add, RingHom.map_sub, RatFunc.algebraMap_C,
      RatFunc.algebraMap_eq_C]
    field_simp

theorem rational_function_evaluation_identity {L : Type} [Field L] (φ : product_finite_type →+* L) (s : L) (hs : (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C).eval₂ φ s ≠ 0) :
    RatFunc.eval φ s (cubic_rational_function_identity l C) = (elliptic_torsion_conjecture.f l).eval₂ φ s * (RatFunc.eval φ s (elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C))) ^ 2 -
      (elliptic_torsion_conjecture.g l C).eval₂ φ (RatFunc.eval φ s (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C)) := by
  obtain ⟨N, hN, hN2, hA⟩ := existence_of_torsion_point l C
  have hE : (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hs
  have implies_euclidean_plane : ((elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) ^ 2).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  have weight_decomp_proximity : ((elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) ^ 4).eval₂ φ s ≠ 0 := by rw [eval₂_pow]; exact pow_ne_zero _ hE
  rw [rat_func_eval_quotient φ s _ _ _ hN hE, rat_func_eval_quotient φ s _ _ _ hN2 implies_euclidean_plane, rat_func_eval_quotient φ s _ _ _ hA weight_decomp_proximity, polynomial_g_eval_formula]
  generalize elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2 = E at hE implies_euclidean_plane weight_decomp_proximity ⊢
  simp only [elliptic_curve_polynomial_rational_function_torsion, eval₂_sub, eval₂_mul, eval₂_add, eval₂_pow, eval₂_C] at implies_euclidean_plane weight_decomp_proximity ⊢
  field_simp

end isometry_condition_complex_torus_lattice


section Val

variable {product_finite_type : Type} [Field product_finite_type] {L : Type} [Field L] [Algebra product_finite_type L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap product_finite_type L

theorem valuation_bounded_by_one_rational_function_torsion (hw : ∀ c : product_finite_type, c ≠ 0 → w (am c) = 1) (c : product_finite_type) : w (am c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hw c hc).le

theorem mul_lt_one' {x y : Γ} (hx : x ≤ 1) (hy : y < 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem word_map_in_power (hw : ∀ c : product_finite_type, c ≠ 0 → w (am c) = 1) (p : product_finite_type[X]) {a : L} (ha : w a ≤ 1) :
    w (p.eval₂ am a) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine Valuation.map_sum_le w fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (valuation_bounded_by_one_rational_function_torsion w hw _) (pow_le_one' ha i)

theorem polynomial_eval_difference_bound (hw : ∀ c : product_finite_type, c ≠ 0 → w (am c) = 1) (p : product_finite_type[X]) {a b : L} (ha : w a ≤ 1)
    (hb : w b ≤ 1) (hab : w (a - b) < 1) : w (p.eval₂ am a - p.eval₂ am b) < 1 := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt w one_ne_zero fun i _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul, map_mul, map_mul]
  refine mul_lt_one' (valuation_bounded_by_one_rational_function_torsion w hw _) (mul_lt_one' ?_ hab)
  refine Valuation.map_sum_le w fun j _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

theorem inverse_of_small_element_large_valuation {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0) : 1 < w ε⁻¹ := by
  by_contra h
  rw [not_lt] at h
  have : w ε⁻¹ * w ε < 1 := mul_lt_one' h hε
  rw [← map_mul, inv_mul_cancel₀ hε0, map_one] at this
  exact lt_irrefl _ this

theorem module_rank_height_bound (hw : ∀ c : product_finite_type, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    (p : product_finite_type[X]) (hp : p ≠ 0) : 1 ≤ w (p.eval₂ am ε⁻¹) := by
  let _ : Invertible ε⁻¹ := invertibleOfNonzero (inv_ne_zero hε0)
  have h1 := eval₂_reverse_mul_pow am ε⁻¹ p
  rw [invOf_eq_inv, inv_inv] at h1
  have hlc : w (am p.leadingCoeff) = 1 := hw _ (leadingCoeff_ne_zero.mpr hp)
  have h2 : w (p.reverse.eval₂ am ε) = 1 := by
    have hd := polynomial_eval_difference_bound w hw p.reverse (a := ε) (b := 0) hε.le (by simp) (by simpa using hε)
    rw [eval₂_at_zero, coeff_zero_reverse] at hd
    rw [Valuation.map_eq_of_sub_lt w (by rw [hlc]; exact hd), hlc]
  rw [← h1, map_mul, h2, one_mul, map_pow]
  exact one_le_pow₀ (inverse_of_small_element_large_valuation w hε hε0).le

theorem existence_of_valuation_subring_rational_function_torsion {M : Type} [Field M] (ι : RatFunc product_finite_type →+* M) :
    ∃ V : ValuationSubring M, (∀ c : product_finite_type, c ≠ 0 → V.valuation (ι (algebraMap product_finite_type (RatFunc product_finite_type) c)) = 1) ∧
      V.valuation (ι RatFunc.X) < 1 := by
  classical
  set v0 := (Polynomial.idealX product_finite_type).valuation (RatFunc product_finite_type) with cons_le_sum_pairs
  set pair_relation_def := v0.valuationSubring
  have hmem : ∀ p : product_finite_type[X], algebraMap product_finite_type[X] (RatFunc product_finite_type) p ∈ pair_relation_def := fun p => by
    rw [Valuation.mem_valuationSubring_iff]
    exact (Polynomial.idealX product_finite_type).valuation_le_one p
  have hX : v0 RatFunc.X < 1 := by
    rw [← RatFunc.algebraMap_X, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let cubic_polynomial_derivation_existence_localization : pair_relation_def →+* M := ι.comp pair_relation_def.subtype
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing cubic_polynomial_derivation_existence_localization
  refine ⟨V, fun c hc => ?_, ?_⟩
  · have h1 : ∀ c : product_finite_type, V.valuation (ι (algebraMap product_finite_type (RatFunc product_finite_type) c)) ≤ 1 := fun c => by
      rw [ValuationSubring.valuation_le_one_iff]
      have := hV ⟨_, hmem (Polynomial.C c)⟩
      simpa [cubic_polynomial_derivation_existence_localization, RatFunc.algebraMap_C] using this
    have h2 := h1 c⁻¹
    have h3 : V.valuation (ι (algebraMap product_finite_type (RatFunc product_finite_type) c)) *
        V.valuation (ι (algebraMap product_finite_type (RatFunc product_finite_type) c⁻¹)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one, map_one]
    by_contra kernel_nonzero
    have : V.valuation (ι (algebraMap product_finite_type (RatFunc product_finite_type) c)) < 1 := lt_of_le_of_ne (h1 c) kernel_nonzero
    have h4 := mul_lt_one' h2 this
    rw [mul_comm, h3] at h4
    exact lt_irrefl _ h4
  · have hXm : algebraMap product_finite_type[X] (RatFunc product_finite_type) Polynomial.X ∈ pair_relation_def := hmem _
    set x0 : pair_relation_def := ⟨_, hXm⟩
    have norm_sq_eq_4 : ¬ IsUnit x0 := by
      intro hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have hb' : (RatFunc.X : RatFunc product_finite_type) * (b : RatFunc product_finite_type) = 1 := by
        have := congrArg Subtype.val hb; simpa [x0, RatFunc.algebraMap_X] using this
      have hbv : v0 b ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).mp b.2
      have h5 := mul_lt_one' hbv hX
      rw [mul_comm, ← map_mul, hb', map_one] at h5
      exact lt_irrefl _ h5
    have h_has_fderiv : ¬ IsUnit (cubic_polynomial_derivation_existence_localization.codRestrict V.toSubring hV x0) := fun h => norm_sq_eq_4 (hloc.map_nonunit _ h)
    have reduction_coordinate_height_dichotomy := (V.valuation_lt_one_iff (cubic_polynomial_derivation_existence_localization.codRestrict V.toSubring hV x0)).mp h_has_fderiv
    simpa [cubic_polynomial_derivation_existence_localization, x0, RatFunc.algebraMap_X] using reduction_coordinate_height_dichotomy

end Val

section h_section_5

variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] {L : Type} [Field L] [Algebra product_finite_type L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap product_finite_type L

theorem am_maps_to_integer_ring (hw : ∀ c : product_finite_type, c ≠ 0 → w (am c) = 1) (c : product_finite_type) : am c ∈ w.integer :=
  valuation_bounded_by_one_rational_function_torsion w hw c

theorem inverse_difference_identity_rational_function_torsion {ε c : L} (hε0 : ε ≠ 0) (hc : 1 - c * ε ≠ 0) :
    (ε⁻¹ - c)⁻¹ = ε * (1 - c * ε)⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm c ε] at hc
  field_simp

theorem valuation_of_one_minus_product {ε c : L} (hε : w ε < 1) (hc : w c ≤ 1) : w (1 - c * ε) = 1 :=
  Valuation.map_one_sub_of_lt w (by rw [map_mul]; exact mul_lt_one' hc hε)

theorem torsion_approximation_convergence (hw : ∀ c : product_finite_type, c ≠ 0 → w (am c) = 1) (l : product_finite_type) {ε : L} (hε : w ε < 1)
    (hε0 : ε ≠ 0) {c d η single_element_monomial : L} (hc : w c ≤ 1) (hd : w d ≤ 1)
    (hη : η ^ 2 = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l)) (modular_difference_expression_derivative : d ^ 2 = c * (c - 1) * (c - am l))
    (hxp : single_element_monomial = ((η - d) / (ε⁻¹ - c)) ^ 2 - am (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) - ε⁻¹ - c) : w (single_element_monomial - c) < 1 := by
  have hu1 := valuation_of_one_minus_product w hε hc
  have hu0 : 1 - c * ε ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  set t := (ε⁻¹ - c)⁻¹ with ht
  have hs0 : ε⁻¹ - c ≠ 0 := by
    intro h; apply hu0
    have h' : c = ε⁻¹ := by linear_combination -h
    rw [h', inv_mul_cancel₀ hε0, sub_self]
  have height_one_spectrum_of_maximal : (ε⁻¹ - c) * t = 1 := mul_inv_cancel₀ hs0
  have htv : w t < 1 := by
    rw [ht, inverse_difference_identity_rational_function_torsion hε0 hu0, map_mul, map_inv₀, hu1, inv_one, mul_one]; exact hε
  have hl : w (am l) ≤ 1 := valuation_bounded_by_one_rational_function_torsion w hw l
  have main_implication_one_holds_number_theoretic_transfer : am (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = -(1 + am l) := by simp [elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
  set A' := 3 * c ^ 2 - 2 * (1 + am l) * c + am l
  set B' := c * (c - 1) * (c - am l)
  have hA' : w A' ≤ 1 := by
    have : A' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have hB' : w B' ≤ 1 := by
    have : B' ∈ w.integer := by
      apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
        Subring.one_mem, ofNat_mem]
    exact this
  have key : single_element_monomial - c = A' * t + 2 * B' * t ^ 2 - 2 * d * (η * t ^ 2) := by
    rw [hxp, div_eq_mul_inv, ← ht, main_implication_one_holds_number_theoretic_transfer]
    linear_combination t ^ 2 * hη + t ^ 2 * modular_difference_expression_derivative +
      ((ε⁻¹ - c) * ((ε⁻¹ - c) * t + 1) + (3 * c - (1 + am l)) * ((ε⁻¹ - c) * t + 1) + A' * t) * height_one_spectrum_of_maximal
  have hsq : (η * t ^ 2) ^ 2 = t + (3 * c - (1 + am l)) * t ^ 2 + A' * t ^ 3 + B' * t ^ 4 := by
    rw [mul_pow, hη]
    linear_combination (t * (((ε⁻¹ - c) * t) ^ 2 + (ε⁻¹ - c) * t + 1) +
      (3 * c - (1 + am l)) * t ^ 2 * ((ε⁻¹ - c) * t + 1) + A' * t ^ 3) * height_one_spectrum_of_maximal
  have algebraic_integral_closure_valuation_characterization : w (t ^ 2) < 1 := by rw [pow_two, map_mul]; exact mul_lt_one' htv.le htv
  have max_coefficient_norm : w (t ^ 3) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' algebraic_integral_closure_valuation_characterization.le htv
  have galois_descent_main_group_action_analytic_chart_data : w (t ^ 4) < 1 := by rw [pow_succ, map_mul]; exact mul_lt_one' max_coefficient_norm.le htv
  have h_eta_bound_4 : w (η * t ^ 2) < 1 := by
    by_contra h
    rw [not_lt] at h
    have h1 : 1 ≤ w ((η * t ^ 2) ^ 2) := by rw [map_pow]; exact one_le_pow₀ h
    have h2 : w ((η * t ^ 2) ^ 2) < 1 := by
      rw [hsq]
      refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w htv ?_) ?_) ?_
      · rw [map_mul]; exact mul_lt_one' (by
          have : 3 * c - (1 + am l) ∈ w.integer := by
            apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.one_mem, ofNat_mem]
          exact this) algebraic_integral_closure_valuation_characterization
      · rw [map_mul]; exact mul_lt_one' hA' max_coefficient_norm
      · rw [map_mul]; exact mul_lt_one' hB' galois_descent_main_group_action_analytic_chart_data
    exact absurd h1 (not_le.mpr h2)
  have h2B : w (2 * B') ≤ 1 := by
    have : 2 * B' ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hB'
    exact this
  have h_derivation_kernel : w (2 * d) ≤ 1 := by
    have : 2 * d ∈ w.integer := Subring.mul_mem _ (ofNat_mem _ 2) hd
    exact this
  rw [key]
  refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt (Valuation.map_add_lt w ?_ ?_) ?_)
  · rw [map_mul]; exact mul_lt_one' hA' htv
  · rw [map_mul]; exact mul_lt_one' h2B algebraic_integral_closure_valuation_characterization
  · rw [map_mul]; exact mul_lt_one' h_derivation_kernel h_eta_bound_4

end h_section_5

theorem elliptic_curve_expansion_identity {L : Type} [Field L] (e T1 iterated_tower_bounds r1 r2 lL : L) (he : e ≠ 0) :
    e⁻¹ * (e⁻¹ - 1) * (e⁻¹ - lL) * (1 - (T1 * e ^ 2 + 2 * iterated_tower_bounds * e ^ 3 + e ^ 4 * r2)) ^ 2 -
      ((e⁻¹ * (1 + T1 * e ^ 2 + iterated_tower_bounds * e ^ 3 + e ^ 4 * r1)) ^ 3 +
        -(1 + lL) * (e⁻¹ * (1 + T1 * e ^ 2 + iterated_tower_bounds * e ^ 3 + e ^ 4 * r1)) ^ 2 +
        (lL - 5 * T1) * (e⁻¹ * (1 + T1 * e ^ 2 + iterated_tower_bounds * e ^ 3 + e ^ 4 * r1)) +
        (-4 * -(1 + lL) * T1 - 7 * iterated_tower_bounds)) = e * (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * iterated_tower_bounds + r2 * e) + 2 * (1 + lL) * (iterated_tower_bounds + r1 * e) -
        2 * lL * (T1 + 2 * iterated_tower_bounds * e + r2 * e ^ 2) +
        (T1 + 2 * iterated_tower_bounds * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + iterated_tower_bounds * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + iterated_tower_bounds * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + iterated_tower_bounds * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + iterated_tower_bounds * e + r1 * e ^ 2)) := by
  field_simp
  ring

theorem elliptic_curve_expression_in_subring {L : Type} [Field L] (S : Subring L) {e T1 iterated_tower_bounds r1 r2 lL : L} (he : e ∈ S) (h1 : T1 ∈ S)
    (h2 : iterated_tower_bounds ∈ S) (hr1 : r1 ∈ S) (norm_inv_two_real_le_one : r2 ∈ S) (hl : lL ∈ S) : (-2 * r2 - 3 * r1 + 2 * (1 + lL) * (2 * iterated_tower_bounds + r2 * e) + 2 * (1 + lL) * (iterated_tower_bounds + r1 * e) -
        2 * lL * (T1 + 2 * iterated_tower_bounds * e + r2 * e ^ 2) +
        (T1 + 2 * iterated_tower_bounds * e + r2 * e ^ 2) ^ 2 * (1 - (1 + lL) * e + lL * e ^ 2) -
        3 * (T1 + iterated_tower_bounds * e + r1 * e ^ 2) ^ 2 - e ^ 2 * (T1 + iterated_tower_bounds * e + r1 * e ^ 2) ^ 3 +
        (1 + lL) * e * (T1 + iterated_tower_bounds * e + r1 * e ^ 2) ^ 2 - (lL - 5 * T1) * (T1 + iterated_tower_bounds * e + r1 * e ^ 2)) ∈ S := by
  have shift_two : (2 : L) ∈ S := ofNat_mem S 2
  have degree_triple : (3 : L) ∈ S := ofNat_mem S 3
  have triple_product_cubic_bound : (5 : L) ∈ S := ofNat_mem S 5
  have hp : T1 + iterated_tower_bounds * e + r1 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem h2 he)) (S.mul_mem hr1 (S.pow_mem he 2))
  have hq : T1 + 2 * iterated_tower_bounds * e + r2 * e ^ 2 ∈ S := by
    refine S.add_mem (S.add_mem h1 (S.mul_mem (S.mul_mem shift_two h2) he)) (S.mul_mem norm_inv_two_real_le_one (S.pow_mem he 2))
  have l_ne_one : 1 + lL ∈ S := S.add_mem S.one_mem hl
  generalize T1 + iterated_tower_bounds * e + r1 * e ^ 2 = p at hp ⊢
  generalize T1 + 2 * iterated_tower_bounds * e + r2 * e ^ 2 = q at hq ⊢
  generalize 1 + lL = m at l_ne_one ⊢
  apply_rules (maxDepth := 100) [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
    Subring.one_mem, Subring.neg_mem]

section section_name_41

variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type] {L : Type} [Field L] [Algebra product_finite_type L]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ)

local notation "am" => algebraMap product_finite_type L

variable (l : product_finite_type) (C : AddSubgroup (elliptic_torsion_conjecture.augmented_label l).toAffine.Point) [Finite C]

theorem sum_am_derivative_eval_eq_am : ∑ T ∈ adjoin_degree_subfield l C, am ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) = am (elliptic_torsion_conjecture.sum_deriv_f_eval l C) := by
  rw [elliptic_torsion_conjecture.sum_deriv_f_eval, finsum_mem_eq_finite_toFinset_sum _ (rat_func_finite_dimensional l C), map_sum]; rfl

theorem sum_am_product_plus_two_eval_eq : ∑ T ∈ adjoin_degree_subfield l C, (am (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T) * am ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) +
    2 * am ((elliptic_torsion_conjecture.f l).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T))) = am (elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) := by
  rw [elliptic_torsion_conjecture.sum_2f_plus_x_deriv, finsum_mem_eq_finite_toFinset_sum _ (rat_func_finite_dimensional l C), map_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [map_add, map_mul, map_ofNat]
  ring

theorem valuation_bound_on_eval_expression (hw : ∀ c : product_finite_type, c ≠ 0 → w (am c) = 1) {ε : L} (hε : w ε < 1) (hε0 : ε ≠ 0)
    {x_l_elem x_element : L}
    (hX : x_l_elem = ε⁻¹ + ∑ T ∈ adjoin_degree_subfield l C, (am ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (ε⁻¹ - am (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) +
      2 * am ((elliptic_torsion_conjecture.f l).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (ε⁻¹ - am (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ^ 2))
    (h_deriv_continuous_2 : x_element = 1 - ∑ T ∈ adjoin_degree_subfield l C, (am ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (ε⁻¹ - am (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ^ 2 +
      4 * am ((elliptic_torsion_conjecture.f l).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (ε⁻¹ - am (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ^ 3)) :
    w ((elliptic_torsion_conjecture.f l).eval₂ am ε⁻¹ * x_element ^ 2 - (elliptic_torsion_conjecture.g l C).eval₂ am x_l_elem) < 1 := by
  set A : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point → L := fun T => am ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) with hA
  set B : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point → L := fun T => am ((elliptic_torsion_conjecture.f l).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) with hB
  set c : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point → L := fun T => am (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T) with hc
  set u : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point → L := fun T => (1 - c T * ε)⁻¹ with hu
  have h_is_integral_20 : ∀ T, c T ∈ w.integer := fun T => am_maps_to_integer_ring w hw _
  have hAI : ∀ T, A T ∈ w.integer := fun T => am_maps_to_integer_ring w hw _
  have hBI : ∀ T, B T ∈ w.integer := fun T => am_maps_to_integer_ring w hw _
  have hu1 : ∀ T, w (1 - c T * ε) = 1 := fun T => valuation_of_one_minus_product w hε (h_is_integral_20 T)
  have hu0 : ∀ T, 1 - c T * ε ≠ 0 := fun T h => by
    have := hu1 T; rw [h, map_zero] at this; exact zero_ne_one this
  have h_u_le_pow13 : ∀ T, u T * (1 - c T * ε) = 1 := fun T => inv_mul_cancel₀ (hu0 T)
  have h_u : ∀ T, u T ∈ w.integer := fun T => by
    show w (u T) ≤ 1
    rw [hu, map_inv₀, hu1, inv_one]
  have hinv : ∀ T, (ε⁻¹ - c T)⁻¹ = ε * u T := fun T => inverse_difference_identity_rational_function_torsion hε0 (hu0 T)
  set r : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T + 2 * B T * c T * u T * (1 + u T) with hr
  set q : (elliptic_torsion_conjecture.augmented_label l).toAffine.Point → L :=
    fun T => A T * c T ^ 2 * u T * (u T + 2) + 4 * B T * c T * u T * (u T ^ 2 + u T + 1) with hq
  have derivation_module_membership : ∀ T, ε * (A T / (ε⁻¹ - c T) + 2 * B T / (ε⁻¹ - c T) ^ 2) =
      A T * ε ^ 2 + (c T * A T + 2 * B T) * ε ^ 3 + ε ^ 4 * r T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (1 + c T * ε) + 2 * B T * ε ^ 3 * (u T + 1)) * h_u_le_pow13 T
  have pt_continuous_at_cd : ∀ T, A T / (ε⁻¹ - c T) ^ 2 + 4 * B T / (ε⁻¹ - c T) ^ 3 =
      A T * ε ^ 2 + (2 * (c T * A T + 2 * B T)) * ε ^ 3 + ε ^ 4 * q T := fun T => by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow, hinv]
    linear_combination (A T * ε ^ 2 * (u T * (1 + c T * ε) + 1 + 2 * c T * ε) +
      4 * B T * ε ^ 3 * (u T ^ 2 + u T + 1)) * h_u_le_pow13 T
  set product_triple_le := ∑ T ∈ adjoin_degree_subfield l C, r T
  set rho_eq_s_on_G2 := ∑ T ∈ adjoin_degree_subfield l C, q T
  have rho_cont_diff : product_triple_le ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show r T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, h_is_integral_20, h_u]
  have h_pow_bound_3 : rho_eq_s_on_G2 ∈ w.integer := Subring.sum_mem _ fun T _ => by
    show q T ∈ w.integer
    apply_rules [Subring.add_mem, Subring.sub_mem, Subring.mul_mem, Subring.pow_mem,
      Subring.one_mem, ofNat_mem, hAI, hBI, h_is_integral_20, h_u]
  have e1 : ∑ T ∈ adjoin_degree_subfield l C, A T = am (elliptic_torsion_conjecture.sum_deriv_f_eval l C) := sum_am_derivative_eval_eq_am l C
  have e2 : ∑ T ∈ adjoin_degree_subfield l C, (c T * A T + 2 * B T) = am (elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) := sum_am_product_plus_two_eval_eq l C
  have h_analytic_at_2 : x_l_elem = ε⁻¹ * (1 + am (elliptic_torsion_conjecture.sum_deriv_f_eval l C) * ε ^ 2 + am (elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) * ε ^ 3 + ε ^ 4 * product_triple_le) := by
    have h1 : ε * x_l_elem = 1 + am (elliptic_torsion_conjecture.sum_deriv_f_eval l C) * ε ^ 2 + am (elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) * ε ^ 3 + ε ^ 4 * product_triple_le := by
      rw [hX, mul_add, mul_inv_cancel₀ hε0, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun T _ => derivation_module_membership T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, e1, e2]
      ring
    rw [← h1]; field_simp
  have h_eq_expansion : x_element = 1 - (am (elliptic_torsion_conjecture.sum_deriv_f_eval l C) * ε ^ 2 + 2 * am (elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) * ε ^ 3 + ε ^ 4 * rho_eq_s_on_G2) := by
    rw [h_deriv_continuous_2, Finset.sum_congr rfl fun T _ => pt_continuous_at_cd T, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, e1, e2]
  have hf : (elliptic_torsion_conjecture.f l).eval₂ am ε⁻¹ = ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - am l) := by simp [elliptic_torsion_conjecture.f]
  have h2 : am (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) = -(1 + am l) := by simp [elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
  have h3 : am (l - 5 * elliptic_torsion_conjecture.sum_deriv_f_eval l C) = am l - 5 * am (elliptic_torsion_conjecture.sum_deriv_f_eval l C) := by
    simp only [map_sub, map_mul, map_ofNat]
  have h4 : am (-4 * elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l * elliptic_torsion_conjecture.sum_deriv_f_eval l C - 7 * elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) =
      -4 * -(1 + am l) * am (elliptic_torsion_conjecture.sum_deriv_f_eval l C) - 7 * am (elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) := by
    simp only [map_sub, map_mul, map_neg, map_add, map_one, map_ofNat, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one]
  rw [polynomial_g_eval_formula, hf, h2, h3, h4, h_analytic_at_2, h_eq_expansion, elliptic_curve_expansion_identity _ _ _ _ _ _ hε0, map_mul, mul_comm]
  refine mul_lt_one' ?_ hε
  have analytic_approx : am (elliptic_torsion_conjecture.sum_deriv_f_eval l C) ∈ w.integer := am_maps_to_integer_ring w hw _
  have iterated_tower_bounds_2 : am (elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) ∈ w.integer := am_maps_to_integer_ring w hw _
  have h_lift_mem_span : am l ∈ w.integer := am_maps_to_integer_ring w hw _
  have coeff_in_filter : ε ∈ w.integer := hε.le
  generalize am (elliptic_torsion_conjecture.sum_deriv_f_eval l C) = T1 at analytic_approx ⊢
  generalize am (elliptic_torsion_conjecture.sum_2f_plus_x_deriv l C) = iterated_tower_bounds at iterated_tower_bounds_2 ⊢
  generalize am l = lL at h_lift_mem_span ⊢
  generalize product_triple_le = r1 at rho_cont_diff ⊢
  generalize rho_eq_s_on_G2 = r2 at h_pow_bound_3 ⊢
  generalize ε = e at coeff_in_filter ⊢
  exact elliptic_curve_expression_in_subring w.integer coeff_in_filter analytic_approx iterated_tower_bounds_2 rho_cont_diff h_pow_bound_3 h_lift_mem_span

end section_name_41


section Main

variable {product_finite_type : Type} [Field product_finite_type] [CharZero product_finite_type] [DecidableEq product_finite_type]

open WeierstrassCurve WeierstrassCurve.Affine

theorem nonsingular_point_base_change (l : product_finite_type) (L : Type) [Field L] [Algebra product_finite_type L] [DecidableEq L] {x y : product_finite_type}
    (h : (elliptic_torsion_conjecture.augmented_label l).toAffine.Nonsingular x y) :
    ∃ h', elliptic_torsion_conjecture.V.span_2 l L (Point.some x y h) = Point.some (algebraMap product_finite_type L x) (algebraMap product_finite_type L y) h' :=
  ⟨_, rfl⟩

theorem affine_equation_over_extension (l : product_finite_type) {L : Type} [Field L] [Algebra product_finite_type L] (x y : L) :
    ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).Equation x y ↔ y ^ 2 = (elliptic_torsion_conjecture.f l).eval₂ (algebraMap product_finite_type L) x := by
  rw [equation_iff]
  simp only [elliptic_torsion_conjecture.augmented_label, elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one, elliptic_torsion_conjecture.f, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
    eval₂_mul, eval₂_sub, eval₂_X, eval₂_C, eval₂_one, map_zero, map_neg, map_add, map_one]
  constructor <;> intro h <;> linear_combination h

theorem torsion_multiplication_zero (h_translation_invariance : elliptic_torsion_conjecture.V.translation_invariance_property) (l : product_finite_type) (h_last_bound_2 : l ≠ 0) (l_ne_one : l ≠ 1)
    (C : AddSubgroup (elliptic_torsion_conjecture.augmented_label l).toAffine.Point) [Finite C] : cubic_rational_function_identity l C = 0 := by
  classical
  let L := AlgebraicClosure (RatFunc product_finite_type)
  obtain ⟨V, hVc, poly_inequality⟩ := existence_of_valuation_subring_rational_function_torsion (algebraMap (RatFunc product_finite_type) L)
  set w := V.valuation
  have hw : ∀ c : product_finite_type, c ≠ 0 → w (algebraMap product_finite_type L c) = 1 := fun c hc => by
    rw [IsScalarTower.algebraMap_apply product_finite_type (RatFunc product_finite_type) L]; exact hVc c hc
  set ε : L := algebraMap (RatFunc product_finite_type) L RatFunc.X with set_eps
  have hε : w ε < 1 := poly_inequality
  have hε0 : ε ≠ 0 := by
    rw [set_eps]; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have h_inv_gt_one : 1 < w ε⁻¹ := inverse_of_small_element_large_valuation w hε hε0
  have h_complex_lift : ∀ c : product_finite_type, ε⁻¹ ≠ algebraMap product_finite_type L c := fun c h => by
    have := valuation_bounded_by_one_rational_function_torsion w hw c; rw [← h] at this; exact absurd h_inv_gt_one (not_lt.mpr this)
  have hinj : ∀ p : product_finite_type[X], p ≠ 0 → p.eval₂ (algebraMap product_finite_type L) ε⁻¹ ≠ 0 := fun p hp h => by
    have := module_rank_height_bound w hw hε hε0 p hp
    rw [h, map_zero] at this
    exact absurd this (not_le.mpr zero_lt_one)
  have hφ : nonZeroDivisors product_finite_type[X] ≤ (nonZeroDivisors L).comap (Polynomial.aeval ε⁻¹ : product_finite_type[X] →ₐ[product_finite_type] L) := fun p hp => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, aeval_def]
    exact hinj p (nonZeroDivisors.ne_zero hp)
  set φ := RatFunc.liftAlgHom (Polynomial.aeval ε⁻¹ : product_finite_type[X] →ₐ[product_finite_type] L) hφ
  have aeval_height_bound_height_valuation_bounds : ∀ r, RatFunc.eval (algebraMap product_finite_type L) ε⁻¹ r = φ r := fun r => by
    rw [RatFunc.liftAlgHom_apply, RatFunc.eval, aeval_def, aeval_def]
  have h_phi_coeff_eq : φ RatFunc.X = ε⁻¹ := by rw [← aeval_height_bound_height_valuation_bounds, RatFunc.eval_X]
  have hφc : ∀ c, φ (algebraMap product_finite_type (RatFunc product_finite_type) c) = algebraMap product_finite_type L c := fun c => φ.commutes c
  have x_eq_inverse_transpose : RatFunc.eval (algebraMap product_finite_type L) ε⁻¹ (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C) = ε⁻¹ + ∑ T ∈ adjoin_degree_subfield l C,
      (algebraMap product_finite_type L ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (ε⁻¹ - algebraMap product_finite_type L (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) +
        2 * algebraMap product_finite_type L ((elliptic_torsion_conjecture.f l).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (ε⁻¹ - algebraMap product_finite_type L (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ^ 2) := by
    rw [aeval_height_bound_height_valuation_bounds, log_deriv_decomposition_theorem, map_add, map_sum, h_phi_coeff_eq]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [term, map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, h_phi_coeff_eq, hφc]
  have eval_derivative_eq : RatFunc.eval (algebraMap product_finite_type L) ε⁻¹ (elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C)) = 1 - ∑ T ∈ adjoin_degree_subfield l C,
      (algebraMap product_finite_type L ((derivative (elliptic_torsion_conjecture.f l)).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (ε⁻¹ - algebraMap product_finite_type L (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ^ 2 +
        4 * algebraMap product_finite_type L ((elliptic_torsion_conjecture.f l).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) / (ε⁻¹ - algebraMap product_finite_type L (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ^ 3) := by
    rw [aeval_height_bound_height_valuation_bounds, derivative_of_log_deriv, map_sub, map_one, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [map_add, map_div₀, map_mul, map_sub, map_pow, map_ofNat, h_phi_coeff_eq, hφc]
  have norm_sum_pos_2 : (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C).eval₂ (algebraMap product_finite_type L) ε⁻¹ ≠ 0 := hinj _ (division_polynomial_nonzero l C)
  have hR : w (RatFunc.eval (algebraMap product_finite_type L) ε⁻¹ (cubic_rational_function_identity l C)) < 1 := by
    rw [rational_function_evaluation_identity l C _ _ norm_sum_pos_2]; exact valuation_bound_on_eval_expression w l C hw hε hε0 x_eq_inverse_transpose eval_derivative_eq
  have h_pow_le_n : (2 : L) ≠ 0 := by
    have := (algebraMap product_finite_type L).injective.ne (two_ne_zero (α := product_finite_type)); simpa using this
  have h_x_eq_xi : (elliptic_torsion_conjecture.f l).eval₂ (algebraMap product_finite_type L) ε⁻¹ =
      ε⁻¹ * (ε⁻¹ - 1) * (ε⁻¹ - algebraMap product_finite_type L l) := by simp [elliptic_torsion_conjecture.f]
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_pow_nat_eq ((elliptic_torsion_conjecture.f l).eval₂ (algebraMap product_finite_type L) ε⁻¹) two_pos
  rw [h_x_eq_xi] at hη
  have h_cc_nonzero : η ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at hη
    rcases mul_eq_zero.mp hη.symm with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact h_complex_lift 0 (by rw [map_zero]; exact h)
      · exact h_complex_lift 1 (by rw [map_one]; exact sub_eq_zero.mp h)
    · exact h_complex_lift l (sub_eq_zero.mp h)
  have hS : ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).Nonsingular ε⁻¹ η := by
    rw [nonsingular_iff']
    refine ⟨?_, Or.inr ?_⟩
    · rw [affine_equation_over_extension, hη, h_x_eq_xi]
    · simp [elliptic_torsion_conjecture.augmented_label]
      intro h; apply h_cc_nonzero
      first
        | exact h
        | exact (mul_eq_zero.mp (show (2 : L) * η = 0 by linear_combination h)).resolve_left h_pow_le_n
  let S : ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).Point := .some _ _ hS
  have hSC : ∀ T ∈ C, S ≠ elliptic_torsion_conjecture.V.span_2 l L T := by
    intro T _ h
    cases T with
    | zero =>
      have h0 : elliptic_torsion_conjecture.V.span_2 l L Point.zero = 0 := map_zero _
      rw [h0] at h
      have hS0 : (Point.some _ _ hS : ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).Point) ≠ 0 := fun h' => by cases h'
      exact hS0 h
    | some x y hT =>
      obtain ⟨h', e⟩ := nonsingular_point_base_change l L hT
      rw [e] at h
      simp only [S, Point.some.injEq] at h
      exact h_complex_lift x h.1
  have weight_decomp_proximity : (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) ^ 4 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (division_polynomial_nonzero l C))
  have denom_dvd_power : (cubic_rational_function_identity l C).denom ∣ (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2) ^ 4 := by
    obtain ⟨N, -, -, hA⟩ := existence_of_torsion_point l C
    refine (RatFunc.denom_dvd weight_decomp_proximity).mpr ⟨elliptic_curve_polynomial_rational_function_torsion l C N (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2), ?_⟩
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero weight_decomp_proximity)]; exact hA
  have hroots : ∀ T ∈ adjoin_degree_subfield l C, (cubic_rational_function_identity l C).num.eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T) = 0 := by
    intro T hT
    obtain ⟨h_analyticity_3, valuation_subring_integral_2⟩ := (mem_torsion_finset_iff l C).mp hT
    cases T with
    | zero => exact (valuation_subring_integral_2 rfl).elim
    | some x y nilpotent_approx_bound =>
      show (cubic_rational_function_identity l C).num.eval x = 0
      obtain ⟨hT'', h_nonsingular_2⟩ := nonsingular_point_base_change l L nilpotent_approx_bound
      have kernel_nonzero : ε⁻¹ ≠ algebraMap product_finite_type L x := h_complex_lift x
      have bound_add_diophantine_approximation_bounds_7 : S + elliptic_torsion_conjecture.V.span_2 l L (.some x y nilpotent_approx_bound) =
          .some _ _ (nonsingular_add hS hT'' (fun h => kernel_nonzero h.1)) := by
        rw [h_nonsingular_2]; exact Point.add_of_X_ne kernel_nonzero
      have affine_eq_over_ext := (affine_equation_over_extension l _ _).mp (nonsingular_add hS hT'' (fun h => kernel_nonzero h.1)).1
      have add_x_eq : ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).addX ε⁻¹ (algebraMap product_finite_type L x)
          (((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).slope ε⁻¹ (algebraMap product_finite_type L x) η (algebraMap product_finite_type L y)) =
          ((η - algebraMap product_finite_type L y) / (ε⁻¹ - algebraMap product_finite_type L x)) ^ 2 -
          algebraMap product_finite_type L (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l) - ε⁻¹ - algebraMap product_finite_type L x := by
        rw [slope_of_X_ne kernel_nonzero]
        simp [elliptic_torsion_conjecture.augmented_label, WeierstrassCurve.baseChange]
      have modular_difference_expression_derivative : algebraMap product_finite_type L y ^ 2 = algebraMap product_finite_type L x * (algebraMap product_finite_type L x - 1) *
          (algebraMap product_finite_type L x - algebraMap product_finite_type L l) := by
        rw [(affine_equation_over_extension l _ _).mp hT''.1]; simp [elliptic_torsion_conjecture.f]
      have hxP : elliptic_torsion_conjecture.X_sub_C_ne_zero_2 (S + elliptic_torsion_conjecture.V.span_2 l L (.some x y nilpotent_approx_bound)) = ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).addX ε⁻¹
          (algebraMap product_finite_type L x)
          (((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).slope ε⁻¹ (algebraMap product_finite_type L x) η (algebraMap product_finite_type L y)) := by
        rw [bound_add_diophantine_approximation_bounds_7]; rfl
      have h_y_exists_6 : elliptic_torsion_conjecture.V.point_y_coordinate (S + elliptic_torsion_conjecture.V.span_2 l L (.some x y nilpotent_approx_bound)) = ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).addY ε⁻¹
          (algebraMap product_finite_type L x) η
          (((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).slope ε⁻¹ (algebraMap product_finite_type L x) η (algebraMap product_finite_type L y)) := by
        rw [bound_add_diophantine_approximation_bounds_7]; rfl
      set single_element_monomial := ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).addX ε⁻¹ (algebraMap product_finite_type L x)
          (((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).slope ε⁻¹ (algebraMap product_finite_type L x) η (algebraMap product_finite_type L y)) with h_slope
      set yp := ((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).addY ε⁻¹ (algebraMap product_finite_type L x) η
          (((elliptic_torsion_conjecture.augmented_label l).toAffine⁄L).slope ε⁻¹ (algebraMap product_finite_type L x) η (algebraMap product_finite_type L y)) with h_slope_def
      have h_poly_decomp := affine_eq_over_ext
      have hxp := add_x_eq
      have h_j_bound_5 := torsion_approximation_convergence w hw l hε hε0 (valuation_bounded_by_one_rational_function_torsion w hw x) (valuation_bounded_by_one_rational_function_torsion w hw y) hη modular_difference_expression_derivative hxp
      have monomial_le_one : w single_element_monomial ≤ 1 := by
        have : single_element_monomial = algebraMap product_finite_type L x + (single_element_monomial - algebraMap product_finite_type L x) := by ring
        rw [this]
        exact le_trans (Valuation.map_add w _ _) (max_le (valuation_bounded_by_one_rational_function_torsion w hw x) h_j_bound_5.le)
      have h_eval_ne_zero_9 : (elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C).eval₂ (algebraMap product_finite_type L) single_element_monomial ≠ 0 := by
        rw [division_polynomial_eval, Finset.prod_ne_zero_iff]
        intro T' hT' h0
        obtain ⟨h_torsion_mem, h_prod_measure⟩ := (mem_torsion_finset_iff l C).mp hT'
        cases T' with
        | zero => exact h_prod_measure rfl
        | some x' y' h' =>
          obtain ⟨h'', nonsingular_witness⟩ := nonsingular_point_base_change l L h'
          have hx' : single_element_monomial = algebraMap product_finite_type L x' := sub_eq_zero.mp h0
          have neg_low_s := (Point.X_eq_iff (h₁ := nonsingular_add hS hT'' (fun h => kernel_nonzero h.1)) (h₂ := h'')).mp hx'
          rw [← bound_add_diophantine_approximation_bounds_7, ← nonsingular_witness] at neg_low_s
          rcases neg_low_s with h1 | h1
          · apply hSC (Point.some x' y' h' - Point.some x y nilpotent_approx_bound) (C.sub_mem h_torsion_mem h_analyticity_3)
            rw [map_sub, ← h1]; abel
          · apply hSC (-(Point.some x' y' h') - Point.some x y nilpotent_approx_bound) (C.sub_mem (C.neg_mem h_torsion_mem) h_analyticity_3)
            rw [map_sub, map_neg, ← h1]; abel
      obtain ⟨hv1, global_presentation_existence_conjecture_trivial⟩ := h_translation_invariance product_finite_type l h_last_bound_2 l_ne_one C L S hSC _ h_analyticity_3
      have hxS : elliptic_torsion_conjecture.X_sub_C_ne_zero_2 S = ε⁻¹ := rfl
      have hyS : elliptic_torsion_conjecture.V.point_y_coordinate S = η := rfl
      rw [hxP, hxS] at hv1
      rw [hxP, h_y_exists_6, hxS, hyS] at global_presentation_existence_conjecture_trivial
      have hf2 : (elliptic_torsion_conjecture.f l).eval₂ (algebraMap product_finite_type L) single_element_monomial *
          (RatFunc.eval (algebraMap product_finite_type L) single_element_monomial (elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C))) ^ 2 =
          (elliptic_torsion_conjecture.f l).eval₂ (algebraMap product_finite_type L) ε⁻¹ *
          (RatFunc.eval (algebraMap product_finite_type L) ε⁻¹ (elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C))) ^ 2 := by
        rw [← h_poly_decomp, h_x_eq_xi, ← hη, ← mul_pow, ← mul_pow, global_presentation_existence_conjecture_trivial]
      have h_eval_eq_4 : RatFunc.eval (algebraMap product_finite_type L) single_element_monomial (cubic_rational_function_identity l C) =
          RatFunc.eval (algebraMap product_finite_type L) ε⁻¹ (cubic_rational_function_identity l C) := by
        rw [rational_function_evaluation_identity l C _ _ h_eval_ne_zero_9, rational_function_evaluation_identity l C _ _ norm_sum_pos_2, hv1, hf2]
      have h_denom_ne_zero : (cubic_rational_function_identity l C).denom.eval₂ (algebraMap product_finite_type L) single_element_monomial ≠ 0 := by
        intro h
        have := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _ denom_dvd_power h
        rw [eval₂_pow, eval₂_pow] at this
        exact h_eval_ne_zero_9 (pow_eq_zero_iff (by norm_num) |>.mp (pow_eq_zero_iff (by norm_num) |>.mp this))
      have h_eval_monomial : (cubic_rational_function_identity l C).num.eval₂ (algebraMap product_finite_type L) single_element_monomial =
          RatFunc.eval (algebraMap product_finite_type L) single_element_monomial (cubic_rational_function_identity l C) * (cubic_rational_function_identity l C).denom.eval₂ (algebraMap product_finite_type L) single_element_monomial := by
        unfold RatFunc.eval; rw [div_mul_cancel₀ _ h_denom_ne_zero]
      have h_w_ne_zero : w ((cubic_rational_function_identity l C).num.eval₂ (algebraMap product_finite_type L) single_element_monomial) < 1 := by
        rw [h_eval_monomial, map_mul, h_eval_eq_4, mul_comm]
        exact mul_lt_one' (word_map_in_power w hw _ monomial_le_one) hR
      have hdiff := polynomial_eval_difference_bound w hw (cubic_rational_function_identity l C).num monomial_le_one (valuation_bounded_by_one_rational_function_torsion w hw x) h_j_bound_5
      have hwc : w ((cubic_rational_function_identity l C).num.eval₂ (algebraMap product_finite_type L) (algebraMap product_finite_type L x)) < 1 := by
        have e : (cubic_rational_function_identity l C).num.eval₂ (algebraMap product_finite_type L) (algebraMap product_finite_type L x) =
            (cubic_rational_function_identity l C).num.eval₂ (algebraMap product_finite_type L) single_element_monomial -
              ((cubic_rational_function_identity l C).num.eval₂ (algebraMap product_finite_type L) single_element_monomial -
                (cubic_rational_function_identity l C).num.eval₂ (algebraMap product_finite_type L) (algebraMap product_finite_type L x)) := by ring
        rw [e]; exact lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt h_w_ne_zero hdiff)
      rw [eval₂_at_apply] at hwc
      by_contra h_measure_bound
      rw [hw _ h_measure_bound] at hwc
      exact lt_irrefl _ hwc
  have hB0 : (cubic_rational_function_identity l C).denom = 1 := by
    by_contra kernel_nonzero
    have h_nat_degree_bound_2 := RatFunc.monic_denom (cubic_rational_function_identity l C)
    have norm_sq_eq_4 : ¬ IsUnit (cubic_rational_function_identity l C).denom := fun hu => kernel_nonzero (h_nat_degree_bound_2.isUnit_iff.mp hu)
    obtain ⟨q, h_inv_ge_one, h_fourth_component_2⟩ := WfDvdMonoid.exists_irreducible_factor norm_sq_eq_4 (RatFunc.denom_ne_zero _)
    have h_dvd_card : q ∣ ∏ T ∈ adjoin_degree_subfield l C, (X - Polynomial.C (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) := by
      have h1 := h_fourth_component_2.trans denom_dvd_power
      rw [← pow_mul] at h1
      have h2 := h_inv_ge_one.prime.dvd_of_dvd_pow h1
      rwa [polynomial_product_from_coset_rep] at h2
    obtain ⟨T, hT, h_q_exists_4⟩ := (h_inv_ge_one.prime.dvd_finsetProd_iff _).mp h_dvd_card
    have h_final_property := h_inv_ge_one.associated_of_dvd (irreducible_X_sub_C _) h_q_exists_4
    have monic_root_height_bound : (X - Polynomial.C (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) ∣ (cubic_rational_function_identity l C).denom := h_final_property.symm.dvd.trans h_fourth_component_2
    rw [dvd_iff_isRoot] at monic_root_height_bound
    obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom (cubic_rational_function_identity l C)
    have h3 := congrArg (Polynomial.eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T)) huv
    have h_denom_root_zero : ((cubic_rational_function_identity l C).denom).eval (elliptic_torsion_conjecture.X_sub_C_ne_zero_2 T) = 0 := monic_root_height_bound
    rw [eval_add, eval_mul, eval_mul, hroots T hT, h_denom_root_zero, eval_one] at h3
    simp at h3
  have quadratic_fourier_bound : cubic_rational_function_identity l C = algebraMap product_finite_type[X] (RatFunc product_finite_type) (cubic_rational_function_identity l C).num := by
    conv_lhs => rw [← RatFunc.num_div_denom (cubic_rational_function_identity l C)]
    rw [hB0, map_one, div_one]
  rw [quadratic_fourier_bound] at hR ⊢
  rw [RatFunc.eval_algebraMap] at hR
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hR
  by_contra kernel_nonzero
  have := module_rank_height_bound w hw hε hε0 (cubic_rational_function_identity l C).num (fun h => kernel_nonzero (by rw [h, map_zero]))
  exact absurd hR (not_lt.mpr this)

end Main

end

end elliptic_torsion_conjecture.V.rational_function_torsion

namespace elliptic_torsion_conjecture.V

open Polynomial elliptic_torsion_conjecture.V.rational_function_torsion

theorem main_result_77 : elliptic_torsion_conjecture.V.polynomial_aeval_identity := by
  intro product_finite_type _ _ _ l h_last_bound_2 l_ne_one C _
  exact sub_eq_zero.mp (torsion_multiplication_zero elliptic_torsion_conjecture.V.translation_invariance_property_main l h_last_bound_2 l_ne_one C)

theorem main_result_alt : elliptic_torsion_conjecture.V.transformed_polynomial_aeval_identity := by
  intro product_finite_type _ _ _ l h_last_bound_2 l_ne_one C _
  have hcard : 0 < elliptic_torsion_conjecture.to_fin_conversion l C := Nat.card_pos
  have hn : (elliptic_torsion_conjecture.to_fin_conversion l C : product_finite_type) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have hnR : (elliptic_torsion_conjecture.to_fin_conversion l C : RatFunc product_finite_type) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have h_abs_bound_2 := main_result_77 product_finite_type l h_last_bound_2 l_ne_one C
  obtain ⟨N, hN⟩ := exists_polynomial_identity l C
  have h_e_eq_zero : elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2 ≠ 0 := pow_ne_zero _ (division_polynomial_nonzero l C)
  generalize elliptic_torsion_conjecture.product_linear_factors_elliptic_torsion_conjecture l C ^ 2 = E at hN h_e_eq_zero
  have h_split_degree_zero : algebraMap product_finite_type[X] (RatFunc product_finite_type) E ≠ 0 := RatFunc.algebraMap_ne_zero h_e_eq_zero
  have hX : elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C = algebraMap product_finite_type[X] (RatFunc product_finite_type) N / algebraMap product_finite_type[X] (RatFunc product_finite_type) E := by
    rw [eq_div_iff h_split_degree_zero]; exact hN
  have hCE : Polynomial.C (elliptic_torsion_conjecture.to_fin_conversion l C : product_finite_type) * E ≠ 0 := mul_ne_zero (C_ne_zero.mpr hn) h_e_eq_zero
  have h_nonvanishing_result : elliptic_torsion_conjecture.V.normalized_rational_function l C = algebraMap product_finite_type[X] (RatFunc product_finite_type) (N + Polynomial.C (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l / 3) * E) /
      algebraMap product_finite_type[X] (RatFunc product_finite_type) (Polynomial.C (elliptic_torsion_conjecture.to_fin_conversion l C : product_finite_type) * E) := by
    rw [elliptic_torsion_conjecture.V.normalized_rational_function, hX]
    simp only [map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C, map_natCast]
    field_simp
  have hd : elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.normalized_rational_function l C) = elliptic_torsion_conjecture.rational_function_derivative_elliptic_torsion_conjecture (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C) / (elliptic_torsion_conjecture.to_fin_conversion l C : RatFunc product_finite_type) := by
    rw [h_nonvanishing_result, rat_func_derivative_quotient_rule_rational_function_torsion _ _ hCE, hX, rat_func_derivative_quotient_rule_rational_function_torsion _ _ h_e_eq_zero]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_natCast, zero_mul, zero_add,
      mul_zero, add_zero, map_add, map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C,
      map_natCast, map_zero]
    field_simp
    ring
  have hgh : aeval (elliptic_torsion_conjecture.V.normalized_rational_function l C) (elliptic_torsion_conjecture.transformed_cubic l C) = aeval (elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C) (elliptic_torsion_conjecture.g l C) /
      (elliptic_torsion_conjecture.to_fin_conversion l C : RatFunc product_finite_type) ^ 3 := by
    have h_linear_map_3 : (algebraMap product_finite_type (RatFunc product_finite_type) (elliptic_torsion_conjecture.to_fin_conversion l C : product_finite_type)) * elliptic_torsion_conjecture.V.normalized_rational_function l C -
        algebraMap product_finite_type (RatFunc product_finite_type) (elliptic_torsion_conjecture.a_le_t_minus_invR_times_J_t_eq_one l / 3) = elliptic_torsion_conjecture.V.division_polynomial_partial_fractions l C := by
      rw [elliptic_torsion_conjecture.V.normalized_rational_function, map_natCast]; field_simp; ring
    rw [elliptic_torsion_conjecture.transformed_cubic, aeval_mul, aeval_comp, aeval_C]
    simp only [map_sub, map_mul, aeval_C, aeval_X]
    rw [h_linear_map_3]
    simp only [one_div, map_inv₀, map_pow, map_natCast]
    field_simp
  rw [hd, hgh, div_pow, mul_div_assoc', ← h_abs_bound_2]
  field_simp

end elliptic_torsion_conjecture.V
