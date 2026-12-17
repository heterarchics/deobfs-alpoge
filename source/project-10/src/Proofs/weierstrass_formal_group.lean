module
public import Proofs.formal_group_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries WeierstrassCurve

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma algHom_map_C_eq_algebraMap (ι : k⟦X⟧ →ₐ[k] K) (a : k) : ι (C a) = algebraMap k K a := by
  rw [← ι.commutes a, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

private lemma formal_weierstrass_equation (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : formal_group_curve_eq W P) :
    P.2 * (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) = P.1 ^ 3 := by
  linear_combination hP.2.2

private lemma unit_coefficient_one (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : formal_group_curve_eq W P) :
    constantCoeff (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) = 1 := by
  simp [hP.1, hP.2.1]

private lemma formal_coords_vanish_together (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : formal_group_curve_eq W P) : P.1 = 0 ↔ P.2 = 0 := by
  have boolean_component_weight := unit_coefficient_one W hP
  have cons_le_sum_pairs : (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
      C W.a₆ * P.2 ^ 2) ≠ 0 := fun h => by simp [h] at boolean_component_weight
  have h := formal_weierstrass_equation W hP
  constructor
  · intro ht
    have h0 : P.2 * (1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
        C W.a₆ * P.2 ^ 2) = 0 := by rw [h, ht, zero_pow (by norm_num)]
    exact (mul_eq_zero.mp h0).resolve_right cons_le_sum_pairs
  · intro hw
    rw [hw, zero_mul] at h
    exact (pow_eq_zero_iff (by norm_num)).mp h.symm

private lemma denominator_constant_coeff_one (W : WeierstrassCurve k) {P : k⟦X⟧ × k⟦X⟧}
    (hP : formal_group_curve_eq W P) : constantCoeff (formal_group_derivative_factor W P) = 1 := by
  simp [formal_group_derivative_factor, hP.1, hP.2.1]

private lemma nonsingular_point_from_formal (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K)
    {P : k⟦X⟧ × k⟦X⟧} (hP : formal_group_curve_eq W P) (hU : ι (formal_group_derivative_factor W P) ≠ 0)
    (hw : ι P.2 ≠ 0) {x y : K} (hx : x * ι P.2 = ι P.1) (hy : y * ι P.2 = -1) :
    (W.baseChange K).toAffine.Nonsingular x y := by
  have hrel := congrArg ι hP.2.2
  simp only [formal_group_derivative_factor, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, algHom_map_C_eq_algebraMap]
    at hrel hU
  rw [← hx] at hrel hU
  set w := ι P.2
  have hE : y ^ 2 + algebraMap k K W.a₁ * x * y + algebraMap k K W.a₃ * y -
      (x ^ 3 + algebraMap k K W.a₂ * x ^ 2 + algebraMap k K W.a₄ * x + algebraMap k K W.a₆) =
      0 := by
    have h3 : w ^ 3 * (y ^ 2 + algebraMap k K W.a₁ * x * y + algebraMap k K W.a₃ * y -
        (x ^ 3 + algebraMap k K W.a₂ * x ^ 2 + algebraMap k K W.a₄ * x +
          algebraMap k K W.a₆)) = 0 := by
      linear_combination (w * (y * w - 1) + algebraMap k K W.a₁ * x * w ^ 2 +
        algebraMap k K W.a₃ * w ^ 2) * hy + hrel
    exact (mul_eq_zero.mp h3).resolve_left (pow_ne_zero 3 hw)
  simp only [Affine.nonsingular_iff', Affine.equation_iff', WeierstrassCurve.baseChange,
    WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
    WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
  refine ⟨hE, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨hX, hY⟩ := hc
  apply hU
  linear_combination w * hY - x * w ^ 2 * hX + 3 * w ^ 2 * hE -
    (3 * y * w - 1 + 2 * algebraMap k K W.a₁ * x * w + 3 * algebraMap k K W.a₃ * w) * hy

private lemma constant_coeff_aeval_zero_valuation_height_bounds_5 {s : k⟦X⟧} (hs : constantCoeff s = 0) (p : Polynomial k) :
    constantCoeff (Polynomial.aeval s p) = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    cases n with
    | zero => simp
    | succ n => simp [hs, Polynomial.coeff_monomial]

private lemma nonzero_zero_const_coeff_transcendental {s : k⟦X⟧} (hs : constantCoeff s = 0)
    (hs0 : s ≠ 0) : Transcendental k s := by
  intro halg
  have hint := halg.isIntegral
  apply minpoly.coeff_zero_ne_zero hint hs0
  rw [← constant_coeff_aeval_zero_valuation_height_bounds_5 hs, minpoly.aeval, map_zero]

private lemma transcendental_from_curve_point (W : WeierstrassCurve k) (ι : k⟦X⟧ →ₐ[k] K)
    (hι : Function.Injective ι) {P : k⟦X⟧ × k⟦X⟧} (hP : formal_group_curve_eq W P)
    (ht : P.1 ≠ 0) {x : K} (hx : x * ι P.2 = ι P.1) : Transcendental k x := by
  set v := 1 - C W.a₁ * P.1 - C W.a₂ * P.1 ^ 2 - C W.a₃ * P.2 - C W.a₄ * P.1 * P.2 -
    C W.a₆ * P.2 ^ 2
  have boolean_component_weight : constantCoeff v ≠ 0 := by simp [v, unit_coefficient_one W hP]
  have h_mul_self_sqrt := PowerSeries.mul_inv_cancel v boolean_component_weight
  have tendsto_v : v⁻¹ ≠ 0 := fun h => by simp [h] at h_mul_self_sqrt
  set s := P.1 ^ 2 * v⁻¹ with h_s_def
  have hws : P.2 = P.1 * s := by
    calc P.2 = P.2 * v * v⁻¹ := by rw [mul_assoc, h_mul_self_sqrt, mul_one]
      _ = P.1 * s := by rw [formal_weierstrass_equation W hP, h_s_def]; ring
  have iota_algebra_map : ι P.1 ≠ 0 := (map_ne_zero_iff ι hι).mpr ht
  have hxs : x * ι s = 1 := by
    apply mul_left_cancel₀ iota_algebra_map
    rw [hws, map_mul] at hx
    linear_combination hx
  have inv_in_set : ι s = x⁻¹ := eq_inv_of_mul_eq_one_right hxs
  have hs : constantCoeff s = 0 := by simp [h_s_def, hP.1]
  have hs0 : s ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht) tendsto_v
  intro halg
  apply nonzero_zero_const_coeff_transcendental hs hs0
  rw [← isAlgebraic_algHom_iff ι hι, inv_in_set]
  exact IsAlgebraic.inv_iff.mpr halg

theorem opaque_theorem_transcendental_polar_existence : transcendental_polar_existence := by
  intro k K _ _ _ W ι hι P hP
  by_cases ht : P.1 = 0
  · have hw : P.2 = 0 := (formal_coords_vanish_together W hP).mp ht
    refine ⟨⟨0, Or.inl ⟨ht, rfl⟩, ?_⟩, ?_⟩
    · rintro Q (⟨-, hQ⟩ | ⟨x, y, h, -, -, hy⟩)
      · exact hQ
      · rw [hw, map_zero, mul_zero] at hy
        exact absurd hy (by norm_num)
    · rintro x y h (⟨-, hQ⟩ | ⟨x', y', h', -, -, hy⟩)
      · exact absurd hQ (Affine.Point.some_ne_zero h)
      · rw [hw, map_zero, mul_zero] at hy
        exact absurd hy (by norm_num)
  · have hw : ι P.2 ≠ 0 :=
      (map_ne_zero_iff ι hι).mpr fun h => ht ((formal_coords_vanish_together W hP).mpr h)
    have hU : ι (formal_group_derivative_factor W P) ≠ 0 := by
      rw [map_ne_zero_iff ι hι]
      intro h
      have := denominator_constant_coeff_one W hP
      simp [h] at this
    have hx : ι P.1 / ι P.2 * ι P.2 = ι P.1 := div_mul_cancel₀ _ hw
    have hy : -1 / ι P.2 * ι P.2 = -1 := div_mul_cancel₀ _ hw
    refine ⟨⟨.some _ _ (nonsingular_point_from_formal W ι hP hU hw hx hy),
      Or.inr ⟨_, _, _, rfl, hx, hy⟩, ?_⟩, ?_⟩
    · rintro Q (⟨h0, -⟩ | ⟨x, y, h, rfl, hx', hy'⟩)
      · exact absurd h0 ht
      · have ex : x = ι P.1 / ι P.2 := eq_div_of_mul_eq hw hx'
        have eval_mv_poly_map : y = -1 / ι P.2 := eq_div_of_mul_eq hw hy'
        subst ex eval_mv_poly_map
        rfl
    · rintro x y h (⟨h0, -⟩ | ⟨x', y', h', hQ, hx', -⟩)
      · exact absurd h0 ht
      · rw [Affine.Point.some.injEq] at hQ
        rw [hQ.1]
        exact transcendental_from_curve_point W ι hι hP ht hx'

end valuation_height_bounds_4
