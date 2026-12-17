module
public import Proofs.norm_degree_formula
public import Proofs.valuation_linear_recurrence
public import Proofs.resultant_charpoly_norm

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [transcendental_extension_class_valuation_derivation_degree k L] {A : derivation_structure_standard_etale_charts k L} {s s' : Fin 3 → L}
  {G G' : k[X][Y]} {n : ℕ}

theorem full_triple_polynomial_structure.poly_eval_eq_one_iff_coprime_condition (h : full_triple_polynomial_structure A s G) (h' : full_triple_polynomial_structure A s' G')
    (hn : G.natDegree = n) {P : place_type_measure_minkowski_constructions k L} (hP : P.1 (ratio_first_second s) ≤ 1) :
    P.1 (scaled_derivative_evaluation s' G' / s 0 ^ n) = 1 ↔ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s') (ratio_first_third s') G' P := by
  have hn' : G'.natDegree = n := by
    have e := h.nat_degree_equals_A_degree
    have e' := h'.nat_degree_equals_A_degree
    omega
  have hx : P.1 (s 0) = WithZero.exp (A P) := (h.valuation_bound_iff_condition P).1 hP
  rw [← h'.valuation_condition_equivalence_linear_recurrence_and_polynomial_bounds, valuation_exponential_condition, hn', map_div₀, map_pow, hx,
    div_eq_one_iff_eq (pow_ne_zero _ WithZero.exp_ne_zero), ← WithZero.exp_nsmul]
  simp only [Finsupp.smul_apply, natCast_zsmul]

theorem full_triple_polynomial_structure.resultant_coprime_degree_bound (h : full_triple_polynomial_structure A s G) (h' : full_triple_polynomial_structure A s' G') (hn : G.natDegree = n)
    (h_move_eq_2 : ∀ P : place_type_measure_minkowski_constructions k L, (P.1 (ratio_first_second s) ≤ 1 ∧ P.1 (aeval (ratio_first_second s) (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G)) = 1) ∨
      valuation_derivative_bound_linear_recurrence_and_polynomial_bounds (ratio_first_second s') (ratio_first_third s') G' P) {N : k[X][Y]} (hN : N.natDegree ≤ n)
    (complex_sign_to_zmod2 : scaled_derivative_evaluation s' G' / s 0 ^ n * aevalAeval (ratio_first_second s) (ratio_first_third s) (derivative G) =
      aevalAeval (ratio_first_second s) (ratio_first_third s) N) {c : k[X]} (hc : c * discriminant_resultant_linear_recurrence_and_polynomial_bounds n G = resultant G N n n) :
    c ≠ 0 ∧ c.natDegree = n * n ∧ IsCoprime c (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G) := by
  set x := ratio_first_second s
  set y := ratio_first_third s
  set u := scaled_derivative_evaluation s' G' / s 0 ^ n
  have hG := h.half_module
  have hsep := h.coordinate_field_transcendental_separable
  have := hG.finite_dimensional_extension_adjoin_eval_coefficients
  have hn' : G'.natDegree = n := by
    have e := h.nat_degree_equals_A_degree
    have e' := h'.nat_degree_equals_A_degree
    omega
  have hgy : aevalAeval x y (derivative G) ≠ 0 := hG.minimal_poly_derivative_nonzero_iff.2 hsep
  have e1 := hG.aeval_resultant_eq_norm (derivative G) (m := n - 1)
    (by rw [← hn]; exact natDegree_derivative_le G)
  have e2 := hG.aeval_resultant_eq_norm N hN
  rw [hn] at e1 e2
  have hnorm : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c := by
    have e := congrArg (Algebra.norm k⟮x⟯) complex_sign_to_zmod2
    rw [map_mul, ← e2, ← hc, map_mul, discriminant_resultant_linear_recurrence_and_polynomial_bounds, e1] at e
    exact (mul_right_cancel₀ (Algebra.norm_ne_zero_iff.2 hgy) e)
  have degree_bound_eq_2 : ∀ Q : place_type_measure_minkowski_constructions k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ n := by
    intro Q hQ
    have cone_satisfaction_2 := (h_move_eq_2 Q).resolve_left fun hh => absurd hh.1 (not_le.2 hQ)
    have hex := (h'.valuation_condition_equivalence_linear_recurrence_and_polynomial_bounds Q).2 cone_satisfaction_2
    have hs0 : ¬ valuation_exponential_condition A (s 0) Q := fun hh => absurd ((h.valuation_bound_iff_condition Q).2 hh) (not_le.2 hQ)
    have hs1 := (h.free Q).resolve_left hs0
    have hex' : Q.1 (scaled_derivative_evaluation s' G') = WithZero.exp (A Q) ^ n := by
      rw [← WithZero.exp_nsmul, ← natCast_zsmul, ← hn', ← Finsupp.smul_apply]
      exact hex
    rw [valuation_exponential_condition] at hs1
    simp only [u, x, ratio_first_second, map_div₀, map_pow, hex', hs1, div_pow]
  obtain ⟨hc0, total_coeff_degree⟩ := norm_degree_formula hsep hnorm degree_bound_eq_2
  rw [← hG.natDegree_eq, hn] at total_coeff_degree
  refine ⟨hc0, total_coeff_degree, ?_⟩
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k c (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G)).2 fun a => ?_
  simp only [coe_aeval_eq_eval]
  by_contra hcon
  push Not at hcon
  obtain ⟨hca, hda⟩ := hcon
  refine norm_nonvanishing_at_unit_ball hsep hnorm (a := a) (fun Q hQ => ?_) hca
  have hc1 : Q.1 (algebraMap k L a) ≤ 1 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Q.2.2 a ha).le
  have hxQ : Q.1 x ≤ 1 := by
    rw [← sub_add_cancel x (algebraMap k L a)]
    exact (Q.1.map_add _ _).trans (max_le hQ.le hc1)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (hda : (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G).IsRoot a)
  have hq' : aeval x (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G) = (x - algebraMap k L a) * aeval x q := by
    simpa using congrArg (aeval x) hq
  have integral_valued_implies_bounded_denominator : Q.1 (aeval x q) ≤ 1 := by
    simpa using valuation_le_one_on_aevalAeval Q hxQ
      (valuation_y_bound_from_monic_poly Q hG.monic hG.aeval_eq_zero hxQ) (C q)
  have const_in_ideal : Q.1 (aeval x (discriminant_resultant_linear_recurrence_and_polynomial_bounds n G)) < 1 := by
    rw [hq', map_mul]
    exact (mul_le_of_le_one_right' integral_valued_implies_bounded_denominator).trans_lt hQ
  have cone_satisfaction_2 := (h_move_eq_2 Q).resolve_left fun hh => (hh.2 ▸ const_in_ideal).ne rfl
  exact (h.poly_eval_eq_one_iff_coprime_condition h' hn hxQ).2 cone_satisfaction_2

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
