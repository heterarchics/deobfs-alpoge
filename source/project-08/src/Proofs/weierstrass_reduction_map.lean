module

public import Proofs.weierstrass_torsion_formula
public import Proofs.laurent_constant_coeff

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries WeierstrassCurve
open scoped Classical
open laurent_series_constant_coeff

section Family

variable {K : Type} [Field K] [CharZero K]

private structure reduction_separable_structure (W : WeierstrassCurve (LaurentSeries K))
    (W₀ : WeierstrassCurve K) : Prop where
  short : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0
  coefficients_zero : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0
  laurent_constant_coeff : laurent_series_has_constant_coeff W.a₄ W₀.a₄
  constant_coefficient_2 : laurent_series_has_constant_coeff W.a₆ W₀.a₆
  separable : ∀ x : K, x ^ 3 + W₀.a₄ * x + W₀.a₆ = 0 → 3 * x ^ 2 + W₀.a₄ ≠ 0

variable {W : WeierstrassCurve (LaurentSeries K)} {W₀ : WeierstrassCurve K}

private lemma short_weierstrass_equation {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x y : R} (hxy : V.toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + V.a₄ * x + V.a₆ := by
  have := (Affine.equation_iff x y).1 hxy
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3] at this
  linear_combination this

omit [CharZero K] in
private lemma reduction_separable_structure.reduced_equation_holds (hg : reduction_separable_structure W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : laurent_series_has_constant_coeff x a) (hy : laurent_series_has_constant_coeff y b) :
    b ^ 2 = a ^ 3 + W₀.a₄ * a + W₀.a₆ :=
  (hy.pow 2).unique_2 (by
    rw [short_weierstrass_equation hg.short h]
    exact ((hx.pow 3).add (hg.laurent_constant_coeff.mul hx)).add hg.constant_coefficient_2)

private lemma reduction_separable_structure.reduced_point_nonsingular (hg : reduction_separable_structure W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : laurent_series_has_constant_coeff x a) (hy : laurent_series_has_constant_coeff y b) :
    W₀.toAffine.Nonsingular a b := by
  have e₀ := hg.reduced_equation_holds h hx hy
  obtain ⟨h1, h2, h3⟩ := hg.coefficients_zero
  rw [Affine.nonsingular_iff']
  refine ⟨(Affine.equation_iff a b).2 (by rw [h1, h2, h3]; linear_combination e₀), ?_⟩
  rw [h1, h2, h3]
  by_cases hb : b = 0
  · left
    have hs := hg.separable a (by rw [hb] at e₀; linear_combination -e₀)
    intro h0
    apply hs
    linear_combination -h0
  · right
    intro h0
    apply hb
    have h2b : (2 : K) * b = 0 := by linear_combination h0
    simpa using h2b

omit [CharZero K] in
private lemma reduction_separable_structure.zero_valuation_implies_zero_y_valuation (hg : reduction_separable_structure W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Equation x y) (hx : order_ge 0 x) : order_ge 0 y := by
  by_contra hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (by simp [order_ge])
  obtain ⟨o, ho⟩ := order_top_is_integer hy0
  have hrhs : order_ge 0 (y ^ 2) := by
    rw [short_weierstrass_equation hg.short h]
    have hxr := order_zero_implies_unit hx
    exact (((hxr.pow 3).add (hg.laurent_constant_coeff.mul hxr)).add hg.constant_coefficient_2).unit_coeff_zero
  unfold order_ge at hy hrhs
  rw [ho, not_le, WithTop.coe_lt_coe] at hy
  rw [sq, HahnSeries.orderTop_mul, ho, ← WithTop.coe_add, WithTop.coe_le_coe] at hrhs
  omega

private noncomputable def reduction_map_valuation_height_bounds_5 (hg : reduction_separable_structure W W₀) :
    W.toAffine.Point → W₀.toAffine.Point
  | .zero => 0
  | .some x y h =>
    if hx : order_ge 0 x then
      .some (x.coeff 0) (y.coeff 0) (hg.reduced_point_nonsingular h.1 (order_zero_implies_unit hx)
        (order_zero_implies_unit (hg.zero_valuation_implies_zero_y_valuation h.1 hx)))
    else 0

private lemma reduction_map_nonsingular (hg : reduction_separable_structure W W₀) {x y : LaurentSeries K} {a b : K}
    (h : W.toAffine.Nonsingular x y) (h₀ : W₀.toAffine.Nonsingular a b) (hx : laurent_series_has_constant_coeff x a)
    (hy : laurent_series_has_constant_coeff y b) : reduction_map_valuation_height_bounds_5 hg (.some x y h) = .some a b h₀ := by
  obtain rfl := hx.coeff
  obtain rfl := hy.coeff
  simp only [reduction_map_valuation_height_bounds_5, hx.unit_coeff_zero, ↓reduceDIte]

private lemma reduction_map_pole (hg : reduction_separable_structure W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Nonsingular x y) (hx : ¬ order_ge 0 x) :
    reduction_map_valuation_height_bounds_5 hg (.some x y h) = 0 := by
  simp only [reduction_map_valuation_height_bounds_5, hx, ↓reduceDIte]

private lemma reduction_map_addition (hg : reduction_separable_structure W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₁ b₁ a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₁₀ : W₀.toAffine.Nonsingular a₁ b₁)
    (nonsingular_a2_b2 : W₀.toAffine.Nonsingular a₂ b₂) (lift_exists_2 : laurent_series_has_constant_coeff x₁ a₁) (h_y_const_coeff : laurent_series_has_constant_coeff y₁ b₁)
    (h_const_coeff_2 : laurent_series_has_constant_coeff x₂ a₂) (h_constant_coeff_y : laurent_series_has_constant_coeff y₂ b₂) :
    reduction_map_valuation_height_bounds_5 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₁ b₁ h₁₀ + .some a₂ b₂ nonsingular_a2_b2 := by
  have e₁ := short_weierstrass_equation hg.short h₁.1
  have e₂ := short_weierstrass_equation hg.short h₂.1
  have h_reduced_eq_holds := hg.reduced_equation_holds h₁.1 lift_exists_2 h_y_const_coeff
  have h_reduced_eq := hg.reduced_equation_holds h₂.1 h_const_coeff_2 h_constant_coeff_y
  have r2 : laurent_series_has_constant_coeff (2 : LaurentSeries K) 2 := by simpa using nat_cast_has_constant_coeff (K := K) 2
  have real_inequality_convexity : laurent_series_has_constant_coeff (3 : LaurentSeries K) 3 := by simpa using nat_cast_has_constant_coeff (K := K) 3
  by_cases H₀ : a₁ = a₂ ∧ b₁ = -b₂
  · rw [Affine.Point.add_of_Y_eq H₀.1 (by rw [negY_short_weierstrass hg.coefficients_zero]; exact H₀.2)]
    by_cases H : x₁ = x₂ ∧ y₁ = -y₂
    · rw [Affine.Point.add_of_Y_eq H.1 (by rw [negY_short_weierstrass hg.short]; exact H.2)]
      rfl
    rw [Affine.Point.add_some (by rwa [negY_short_weierstrass hg.short])]
    apply reduction_map_pole
    rw [addX_short_weierstrass hg.short, sub_sub]
    obtain ⟨n, d, c, hs, fin_n_vector, hc, reindex_multiset_element, hd⟩ : ∃ (n d : LaurentSeries K) (c : K),
        W.toAffine.slope x₁ x₂ y₁ y₂ = n / d ∧ laurent_series_has_constant_coeff n c ∧ c ≠ 0 ∧ laurent_series_has_constant_coeff d 0 ∧
          d ≠ 0 := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ -y₂ := fun hy => H ⟨hx, hy⟩
        have h_eval_pair : y₁ = y₂ := by
          have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by
            rw [hx] at e₁
            linear_combination e₁ - e₂
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hy
        have h_place_height_2 : b₁ = b₂ := h_y_const_coeff.unique_2 (by rw [h_eval_pair]; exact h_constant_coeff_y)
        have hb : b₁ = 0 := by
          have h2b : (2 : K) * b₁ = 0 := by linear_combination h_place_height_2 + H₀.2
          simpa using h2b
        refine ⟨3 * x₁ ^ 2 + W.a₄, 2 * y₁, 3 * a₁ ^ 2 + W₀.a₄, slope_doubling_short_weierstrass hg.short hx hy,
          (real_inequality_convexity.mul (lift_exists_2.pow 2)).add hg.laurent_constant_coeff,
          hg.separable a₁ (by rw [hb] at h_reduced_eq_holds; linear_combination -h_reduced_eq_holds),
          by simpa [hb] using r2.mul h_y_const_coeff, ?_⟩
        intro h0
        have hy0 : y₁ = 0 := (mul_eq_zero.1 h0).resolve_left (r2.ne_zero_of_equiv two_ne_zero)
        exact hy (by rw [← h_eval_pair, hy0]; simp)
      · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
        have reindex_multiset_element : laurent_series_has_constant_coeff (x₁ - x₂) 0 := by simpa [H₀.1] using lift_exists_2.sub_2 h_const_coeff_2
        rw [Affine.slope_of_X_ne hx]
        by_cases hb : b₁ = 0
        · have hb₂ : b₂ = 0 := by
            have h' := H₀.2
            rw [hb] at h'
            linear_combination h'
          have rank_bound_height_bound_monomial_system : laurent_series_has_constant_coeff (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((lift_exists_2.pow 2).add (lift_exists_2.mul h_const_coeff_2)).add (h_const_coeff_2.pow 2)).add hg.laurent_constant_coeff
            rw [← H₀.1] at h'
            convert h' using 1
            ring
          have hc := hg.separable a₁ (by rw [hb] at h_reduced_eq_holds; linear_combination -h_reduced_eq_holds)
          have hD : y₁ + y₂ ≠ 0 := by
            intro h0
            have hm : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) = 0 := by
              linear_combination e₂ - e₁ + (y₁ - y₂) * h0
            rcases mul_eq_zero.1 hm with h | h
            · exact hd h
            · exact hc (rank_bound_height_bound_monomial_system.unique_2 (by rw [h]; exact zero_has_constant_coeff_zero))
          refine ⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄, y₁ + y₂, _, ?_, rank_bound_height_bound_monomial_system, hc,
            by simpa [hb, hb₂] using h_y_const_coeff.add h_constant_coeff_y, hD⟩
          rw [div_eq_div_iff hd hD]
          linear_combination e₁ - e₂
        · refine ⟨y₁ - y₂, x₁ - x₂, b₁ - b₂, rfl, h_y_const_coeff.sub_2 h_constant_coeff_y, ?_, reindex_multiset_element, hd⟩
          intro h
          apply hb
          linear_combination (h + H₀.2) / 2
    rw [hs]
    exact no_square_root_of_nonsquare fin_n_vector hc reindex_multiset_element hd (lift_exists_2.add h_const_coeff_2)
  · have negy_not_equal : ¬(a₁ = a₂ ∧ b₁ = W₀.toAffine.negY a₂ b₂) := by rwa [negY_short_weierstrass hg.coefficients_zero]
    have H : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
      rw [negY_short_weierstrass hg.short]
      rintro ⟨hx, hy⟩
      exact H₀ ⟨lift_exists_2.unique_2 (by rw [hx]; exact h_const_coeff_2), h_y_const_coeff.unique_2 (by rw [hy]; exact h_constant_coeff_y.tag_negate)⟩
    rw [Affine.Point.add_some H, Affine.Point.add_some negy_not_equal]
    have int_to_zmod_reduction : laurent_series_has_constant_coeff (W.toAffine.slope x₁ x₂ y₁ y₂) (W₀.toAffine.slope a₁ a₂ b₁ b₂) := by
      by_cases ha : a₁ = a₂
      · have hb : b₁ ≠ -b₂ := fun hb => H₀ ⟨ha, hb⟩
        have h_place_height_2 : b₁ = b₂ := by
          have hm : (b₁ - b₂) * (b₁ + b₂) = 0 := by
            rw [ha] at h_reduced_eq_holds
            linear_combination h_reduced_eq_holds - h_reduced_eq
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hb
        have corollary_Q : (2 : K) * b₁ ≠ 0 := by
          intro h
          apply hb
          have hb' : b₁ = 0 := by simpa using h
          rw [← h_place_height_2, hb', neg_zero]
        rw [slope_doubling_short_weierstrass hg.coefficients_zero ha hb]
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ -y₂ := fun hy => hb (h_y_const_coeff.unique_2 (by rw [hy]; exact h_constant_coeff_y.tag_negate))
          rw [slope_doubling_short_weierstrass hg.short hx hy]
          exact ((real_inequality_convexity.mul (lift_exists_2.pow 2)).add hg.laurent_constant_coeff).log_level_div (r2.mul h_y_const_coeff) corollary_Q
        · have hD : laurent_series_has_constant_coeff (y₁ + y₂) (2 * b₁) := by
            have h' := h_y_const_coeff.add h_constant_coeff_y
            rw [← h_place_height_2] at h'
            convert h' using 1
            ring
          have hD0 : y₁ + y₂ ≠ 0 := hD.ne_zero_of_equiv corollary_Q
          have hN : (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ +    x₂ ^ 2 + W.a₄) / (y₁ + y₂) := by
            rw [div_eq_div_iff (sub_ne_zero.2 hx) hD0]
            linear_combination e₁ - e₂
          rw [Affine.slope_of_X_ne hx, hN]
          have rank_bound_height_bound_monomial_system : laurent_series_has_constant_coeff (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((lift_exists_2.pow 2).add (lift_exists_2.mul h_const_coeff_2)).add (h_const_coeff_2.pow 2)).add hg.laurent_constant_coeff
            rw [← ha] at h'
            convert h' using 1
            ring
          exact rank_bound_height_bound_monomial_system.log_level_div hD corollary_Q
      · have hx : x₁ ≠ x₂ := fun hx => ha (lift_exists_2.unique_2 (by rw [hx]; exact h_const_coeff_2))
        rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne ha]
        exact (h_y_const_coeff.sub_2 h_constant_coeff_y).log_level_div (lift_exists_2.sub_2 h_const_coeff_2) (sub_ne_zero.2 ha)
    apply reduction_map_nonsingular
    · rw [addX_short_weierstrass hg.short, addX_short_weierstrass hg.coefficients_zero]
      exact ((int_to_zmod_reduction.pow 2).sub_2 lift_exists_2).sub_2 h_const_coeff_2
    · rw [addY_short_weierstrass hg.short, addY_short_weierstrass hg.coefficients_zero]
      exact ((int_to_zmod_reduction.mul ((((int_to_zmod_reduction.pow 2).sub_2 lift_exists_2).sub_2 h_const_coeff_2).sub_2 lift_exists_2)).add h_y_const_coeff).tag_negate

private lemma reduction_map_add_mixed (hg : reduction_separable_structure W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (nonsingular_a2_b2 : W₀.toAffine.Nonsingular a₂ b₂)
    (hx₁ : ¬ order_ge 0 x₁) (h_const_coeff_2 : laurent_series_has_constant_coeff x₂ a₂) (h_constant_coeff_y : laurent_series_has_constant_coeff y₂ b₂) :
    reduction_map_valuation_height_bounds_5 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₂ b₂ nonsingular_a2_b2 := by
  have e₁ := short_weierstrass_equation hg.short h₁.1
  have r2 : laurent_series_has_constant_coeff (2 : LaurentSeries K) 2 := by simpa using nat_cast_has_constant_coeff (K := K) 2
  have real_inequality_convexity : laurent_series_has_constant_coeff (3 : LaurentSeries K) 3 := by simpa using nat_cast_has_constant_coeff (K := K) 3
  have hx0 : x₁ ≠ 0 := by
    rintro rfl
    exact hx₁ (by simp [order_ge])
  obtain ⟨o, ho⟩ := order_top_is_integer hx0
  have h_o_nonneg : o < 0 := by
    unfold order_ge at hx₁
    rw [ho, not_le] at hx₁
    exact_mod_cast hx₁
  have h_order_ge : order_ge o x₁ := ho.ge
  have h_order_ge_2 : order_ge o x₂ := h_const_coeff_2.unit_coeff_zero.mono h_o_nonneg.le
  have dA := hg.laurent_constant_coeff.unit_coeff_zero
  have d_a_param := hg.constant_coefficient_2.unit_coeff_zero
  have y2_witness := h_constant_coeff_y.unit_coeff_zero
  have d2 := r2.unit_coeff_zero
  have d3 := real_inequality_convexity.unit_coeff_zero
  obtain ⟨q, hq, h_valuation_nonneg⟩ : ∃ q : ℤ, y₁.orderTop = q ∧ 2 * q = 3 * o := by
    have h_prod_bound : order_ge o (W.a₄ * x₁ + W.a₆) :=
      ((dA.mul h_order_ge).mono (by omega)).add (d_a_param.mono h_o_nonneg.le)
    have h_poly_ineq_2 : (x₁ ^ 3).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [pow_succ, sq, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ho,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
      ring
    have hsq : (y₁ ^ 2).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [e₁, add_assoc]
      refine order_eq_of_coeff_ne_zero ((show order_ge (3 * o) (x₁ ^ 3) from h_poly_ineq_2.ge).add
        (h_prod_bound.mono (by omega))) ?_
      rw [HahnSeries.coeff_add, h_prod_bound.coeff_zero_of_order_ge (by omega), add_zero]
      exact HahnSeries.coeff_orderTop_ne h_poly_ineq_2
    have hy0 : y₁ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, HahnSeries.orderTop_zero] at hsq
      exact WithTop.top_ne_coe hsq
    obtain ⟨q, hq⟩ := order_top_is_integer hy0
    refine ⟨q, hq, ?_⟩
    rw [sq, HahnSeries.orderTop_mul, hq, ← WithTop.coe_add, WithTop.coe_inj] at hsq
    omega
  have zero_character_bounded_denominator : q < o := by omega
  have y_one_witness : order_ge q y₁ := hq.ge
  have hx : x₁ ≠ x₂ := by
    intro h
    rw [h] at hx₁
    exact hx₁ h_const_coeff_2.unit_coeff_zero
  have hD : (x₁ - x₂).orderTop = (o : WithTop ℤ) := by
    refine order_eq_of_coeff_ne_zero (h_order_ge.sub_2 h_order_ge_2) ?_
    rw [HahnSeries.coeff_sub, h_const_coeff_2.unit_coeff_zero.coeff_zero_of_order_ge h_o_nonneg, sub_zero]
    exact HahnSeries.coeff_orderTop_ne ho
  obtain ⟨i, equals_lo_times_exp⟩ : ∃ i, i = (x₁ - x₂)⁻¹ := ⟨_, rfl⟩
  have inverse_determinant_scalar : order_ge (-o) i := by
    rw [equals_lo_times_exp]
    exact (inverse_order_top hD).ge
  have hi : (x₁ - x₂) * i = 1 := by
    rw [equals_lo_times_exp]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hx)
  rw [Affine.Point.add_of_X_ne hx]
  apply reduction_map_nonsingular
  · rw [Affine.slope_of_X_ne hx, addX_short_weierstrass hg.short, div_eq_mul_inv, ← equals_lo_times_exp]
    have hx3 : ((y₁ - y₂) * i) ^ 2 - x₁ - x₂ = x₂ + (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) * i * i := by
      linear_combination i ^ 2 * e₁ + (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1) * hi
    rw [hx3]
    have matrix_fderiv : order_ge q (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul h_order_ge).mono (by omega)).add (d_a_param.mono (by omega))).sub_2
        (((d2.mul y_one_witness).mul y2_witness).mono (by omega))).add ((h_constant_coeff_y.pow 2).unit_coeff_zero.mono
          (by omega))).add (((d3.mul h_order_ge).mul (h_const_coeff_2.pow 2).unit_coeff_zero).mono (by omega))
        |>.sub_2 ((r2.mul (h_const_coeff_2.pow 3)).unit_coeff_zero.mono (by omega))
    simpa only [add_zero] using
      h_const_coeff_2.add (order_one_implies_unit_zero (((matrix_fderiv.mul inverse_determinant_scalar).mul inverse_determinant_scalar).mono (by omega)))
  · rw [Affine.slope_of_X_ne hx, addY_short_weierstrass hg.short, div_eq_mul_inv, ← equals_lo_times_exp]
    have h_recursion_snd : -((y₁ - y₂) * i * (((y₁ - y₂) * i) ^ 2 - x₁ - x₂ - x₁) + y₁) =
        y₂ + 2 * y₂ * ((W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 + x₂ ^ 3) *
          (i * i * i)) - ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 -
            2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) * (i * i * i) := by
      linear_combination (2 * y₂ * i ^ 3 - (y₁ - y₂) * i * i ^ 2) * e₁ +
        ((y₁ - y₂) + 2 * y₂ * ((x₁ - x₂) ^ 2 * i ^ 2 + (x₁ - x₂) * i + 1) -
          (y₁ - y₂) * i * (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1)) * hi
    rw [h_recursion_snd]
    have h_order_ge_3 : order_ge (-o + -o + -o) (i * i * i) := (inverse_determinant_scalar.mul inverse_determinant_scalar).mul inverse_determinant_scalar
    have multi_convolution_from_vector : order_ge (2 * o) (W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 +
        x₂ ^ 3) :=
      (((((dA.mul h_order_ge).mono (by omega)).add (d_a_param.mono (by omega))).add
        ((((d3.mul h_order_ge).mul h_order_ge).mul h_const_coeff_2.unit_coeff_zero).mono (by omega))).sub_2
          (((d3.mul h_order_ge).mul (h_const_coeff_2.pow 2).unit_coeff_zero).mono (by omega))).add
        ((h_const_coeff_2.pow 3).unit_coeff_zero.mono (by omega))
    have derivative_of_twist_at_zero : order_ge o (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul h_order_ge).mono (by omega)).add (d_a_param.mono (by omega))).add
        ((h_constant_coeff_y.pow 2).unit_coeff_zero.mono (by omega))).add
          (((d3.mul h_order_ge).mul (h_const_coeff_2.pow 2).unit_coeff_zero).mono (by omega))).sub_2
        ((r2.mul (h_const_coeff_2.pow 3)).unit_coeff_zero.mono (by omega))
    have twisted_derivative : order_ge (q + o) ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) :=
      ((y_one_witness.sub_2 (y2_witness.mono (by omega))).mul derivative_of_twist_at_zero).add
        (((d2.mul (h_constant_coeff_y.pow 2).unit_coeff_zero).mul y_one_witness).mono (by omega))
    have r₁ := order_one_implies_unit_zero ((multi_convolution_from_vector.mul h_order_ge_3).mono (by omega))
    have r₂ := order_one_implies_unit_zero ((twisted_derivative.mul h_order_ge_3).mono (by omega))
    simpa only [mul_zero, add_zero, sub_zero] using (h_constant_coeff_y.add ((r2.mul h_constant_coeff_y).mul r₁)).sub_2 r₂

private lemma height_add_point (hg : reduction_separable_structure W W₀) (P : W.toAffine.Point)
    {x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (h_const_coeff_2 : laurent_series_has_constant_coeff x₂ a₂) (h_constant_coeff_y : laurent_series_has_constant_coeff y₂ b₂) :
    reduction_map_valuation_height_bounds_5 hg (P + .some x₂ y₂ h₂) = reduction_map_valuation_height_bounds_5 hg P + reduction_map_valuation_height_bounds_5 hg (.some x₂ y₂ h₂) := by
  have nonsingular_a2_b2 := hg.reduced_point_nonsingular h₂.1 h_const_coeff_2 h_constant_coeff_y
  rw [reduction_map_nonsingular hg h₂ nonsingular_a2_b2 h_const_coeff_2 h_constant_coeff_y]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change reduction_map_valuation_height_bounds_5 hg (0 + .some x₂ y₂ h₂) = 0 + _
    rw [zero_add, zero_add]
    exact reduction_map_nonsingular hg h₂ nonsingular_a2_b2 h_const_coeff_2 h_constant_coeff_y
  · by_cases hx : order_ge 0 x₁
    · have lift_exists_2 := order_zero_implies_unit hx
      have h_y_const_coeff := order_zero_implies_unit (hg.zero_valuation_implies_zero_y_valuation h₁.1 hx)
      have h₁₀ := hg.reduced_point_nonsingular h₁.1 lift_exists_2 h_y_const_coeff
      rw [reduction_map_nonsingular hg h₁ h₁₀ lift_exists_2 h_y_const_coeff]
      exact reduction_map_addition hg h₁ h₂ h₁₀ nonsingular_a2_b2 lift_exists_2 h_y_const_coeff h_const_coeff_2 h_constant_coeff_y
    · rw [reduction_map_pole hg h₁ hx, zero_add]
      exact reduction_map_add_mixed hg h₁ h₂ nonsingular_a2_b2 hx h_const_coeff_2 h_constant_coeff_y

private lemma height_of_scaled_curve (j₀ : ℤ) :
    reduction_separable_structure (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 K j₀) (weierstrass_curve_j0_t j₀ (0 : K)) := by
  have tower_hom_on_variables : laurent_series_has_constant_coeff (HahnSeries.single 1 1 : LaurentSeries K) 0 :=
    ⟨X, HahnSeries.ofPowerSeries_X, constantCoeff_X⟩
  have h_const_coeff : laurent_series_has_constant_coeff (-27 : LaurentSeries K) (-27) := by
    simpa using (nat_cast_has_constant_coeff (K := K) 27).tag_negate
  have h_laurent_const : laurent_series_has_constant_coeff (-54 : LaurentSeries K) (-54) := by
    simpa using (nat_cast_has_constant_coeff (K := K) 54).tag_negate
  by_cases h : j₀ = 1728
  · refine ⟨by simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t, h], by simp [weierstrass_curve_j0_t, h], ?_, ?_, ?_⟩ <;>
      simp only [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t, h, ↓reduceIte]
    · exact h_const_coeff
    · exact h_laurent_const.mul tower_hom_on_variables
    · intro x h1 h2
      have hx2 : x ^ 2 = 9 := by linear_combination h2 / 3
      have one_le_pow_eighteen : x * 18 = 0 := by linear_combination -h1 + x * hx2
      have hx0 : x = 0 := by simpa using one_le_pow_eighteen
      rw [hx0] at hx2
      norm_num at hx2
  · refine ⟨by simp [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t, h], by simp [weierstrass_curve_j0_t, h], ?_, ?_, ?_⟩ <;>
      simp only [weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, weierstrass_curve_j0_t, h, ↓reduceIte]
    · exact h_const_coeff.mul tower_hom_on_variables
    · exact h_laurent_const
    · intro x h1 h2
      have hx2 : x ^ 2 = 0 := by linear_combination h2 / 3
      have hx0 : x = 0 := by simpa using hx2
      rw [hx0] at h1
      norm_num at h1

end Family

theorem main_result_reduction_to_zero_j_invariant : reduction_to_zero_j_invariant := by
  intro K _ _ j₀ p T x₁ hp p_ge_five hT hx
  have := Fact.mk hp
  have hg := height_of_scaled_curve (K := K) j₀
  rcases T with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, addOrderOf_zero] at hT
    exact absurd hT hp.one_lt.ne
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  have rho_x_equals_T : laurent_series_has_constant_coeff x (constantCoeff x₁) := ⟨x₁, hx.symm, rfl⟩
  have ry := order_zero_implies_unit (hg.zero_valuation_implies_zero_y_valuation h.1 rho_x_equals_T.unit_coeff_zero)
  have hmul : ∀ k : ℕ, reduction_map_valuation_height_bounds_5 hg (k • Affine.Point.some x y h) =
      k • reduction_map_valuation_height_bounds_5 hg (Affine.Point.some x y h) := by
    intro k
    induction k with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, height_add_point hg _ h rho_x_equals_T ry, ih]
  have hpT : p • reduction_map_valuation_height_bounds_5 hg (Affine.Point.some x y h) = 0 := by
    rw [← hmul, ← hT, addOrderOf_nsmul_eq_zero]
    rfl
  have kernel_nonzero : reduction_map_valuation_height_bounds_5 hg (Affine.Point.some x y h) ≠ 0 := by
    rw [reduction_map_nonsingular hg h (hg.reduced_point_nonsingular h.1 rho_x_equals_T ry) rho_x_equals_T ry]
    exact Affine.Point.some_ne_zero _
  have add_order_eq_n : addOrderOf (reduction_map_valuation_height_bounds_5 hg (Affine.Point.some x y h)) = p :=
    addOrderOf_eq_prime hpT kernel_nonzero
  refine ⟨reduction_map_valuation_height_bounds_5 hg (.some x y h), add_order_eq_n, fun k transition_matrix_existence hkp => ?_⟩
  have hk : k • reduction_map_valuation_height_bounds_5 hg (.some x y h) ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [add_order_eq_n] at hdvd
    exact absurd (Nat.le_of_dvd transition_matrix_existence hdvd) (not_le.2 hkp)
  rw [← hmul] at hk ⊢
  generalize hQ : k • Affine.Point.some x y h = Q at hk ⊢
  rcases Q with _ | ⟨u, v, huv⟩
  · exact absurd rfl hk
  by_cases hu : order_ge 0 u
  · obtain ⟨F, hF, hF0⟩ := order_zero_implies_unit hu
    have uniform_exponent_for_power_equality_in_number_fields := order_zero_implies_unit hu
    have flat_energy := order_zero_implies_unit (hg.zero_valuation_implies_zero_y_valuation huv.1 hu)
    refine ⟨F, by simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]; exact hF.symm, ?_⟩
    rw [reduction_map_nonsingular hg huv (hg.reduced_point_nonsingular huv.1 uniform_exponent_for_power_equality_in_number_fields flat_energy) uniform_exponent_for_power_equality_in_number_fields flat_energy]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    exact hF0
  · exact absurd (reduction_map_pole hg huv hu) hk

end valuation_height_bounds_4
