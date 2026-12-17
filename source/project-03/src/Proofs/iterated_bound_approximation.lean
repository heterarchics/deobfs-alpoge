module
public import Proofs.iterated_map_size_bound
public import Proofs.bounded_polynomial_approximation

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d c : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : ℝ} {e : Fin (quadratic_in_m_t g d) → X.K}
  {la : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

private theorem iterated_bound_growth_diophantine_approximation_bounds_5 (hG : good_function_structure_probabilistic_independence_bounds G) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) :
    quadratic_in_m_t g d ≤ G^[i + 4] b := by
  have h₁ : d + 1 ≤ G^[i + 3] b := hG.up (hG.iterate_succ_strict_growth hd) (by omega)
  have h₇ : 7 * (g - 1) ≤ G^[i + 3] b :=
    hG.dual_scalar_mul_le (hG.iterate_bound_1000 (i := i) (by norm_num)) (hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings (hG.up hgb (by omega)))
  show (d + 1) * (7 * (g - 1)) ≤ G^[i + 4] b
  exact hG.dual_scalar_mul_le h₁ h₇

variable (hG : good_function_structure_probabilistic_independence_bounds G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.bounded_generation_structure J e)
  (hE : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la E)
include hG hg hgb hd hc he hE

theorem good_polynomial_condition_diophantine_approximation_bounds_5.indexed_family_bound_at_iterate (a : Fin (quadratic_in_m_t g d)) :
    approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 70] b)
      (e a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) := by
  have hs0 : triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ≠ 0 := hE.ne_zero_of_equiv.1
  have h_component_weight_4 : e a ∈ X.core_K_indexed 4 := he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨A, normalized_cross_term, h_extra_27, hA⟩ := hE.exists_r_mu_bound hg h_component_weight_4
  have h_sum_bound_11 : poly_degree_le (8 * g - 8) E := hE.good_polynomial_divisibility hg
  have quadratic_form_real_part_nonnegativity : 8 * g - 8 ≠ 0 := by omega
  have z_sub_x_ne_zero : 8 * g ≤ G^[i + 3] b := hG.dual_scalar_mul_le (hG.iterate_bound_1000 (by norm_num)) (hG.up hgb (by omega))
  have hn : 8 * g - 8 ≤ G^[i + 3] b := hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings z_sub_x_ne_zero
  have h_size_bound_8 : (make_size_from_height_scaled X.F J).half_module.size E ≤ G^[i + 30] b := good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_iterated_map hG hg hgb hd hc he hE
  have hD : (make_size_from_height_scaled X.F J).half_module.size (derivative E) ≤ G^[i + 30 + 4] b :=
    (make_size_from_height_scaled X.F J).poly_height_instance.derivative_size_bound hG h_size_bound_8
  have group_convolution_form : bounded_height_representations X.F J e (8 * g - 8 - 1) (G^[i + 34 + 10] b)
      (poly_homogeneous_eval (8 * g - 8 - 1) (derivative E) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2)) :=
    polynomial_height_bound_diophantine_approximation_bounds_5 (i := i + 34) hG (hG.up hc (by omega)) (hG.up ((Nat.sub_le _ _).trans hn) (by omega)) hD
  have H_product_rule : bounded_height_representations X.F J e (8 * g - 8) (G^[i + 44] b)
      (poly_homogeneous_eval (8 * g - 8) A (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 1) (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 2)) := by
    have hm := (bounded_height_representations.good_pair_to_element (F := X.F) (J := J) (e := e) (n := 0) a).mul group_convolution_form
    rw [zero_add, show 1 + (8 * g - 8 - 1) = 8 * g - 8 by omega] at hm
    convert hm using 1
    simp only [ratio_first_second, ratio_first_third] at hA
    rw [h_extra_27.homogeneous_to_aevalAeval hs0, h_sum_bound_11.bounded_poly_derivative.homogeneous_to_aevalAeval hs0, ← hA, ← pow_sub_one_mul quadratic_form_real_part_nonnegativity]
    field_simp
  have hAs : (make_size_from_height_scaled X.F J).half_module.size A ≤ G^[i + 44 + 20] b :=
    good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_from_height (i := i + 44) hG hg (hG.up hgb (by omega)) (hG.up hd (by omega))
      (hG.up hc (by omega)) he hE normalized_cross_term h_extra_27 H_product_rule
  exact ⟨A, derivative E, hG.up hAs (by omega), hG.up hD (by omega), hE.ne_zero_of_equiv.2.1, hA⟩

theorem good_polynomial_condition_diophantine_approximation_bounds_5.ratio_bound_at_iterate {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (l l' : Fin (quadratic_in_m_t g d) → Fin (c' + 1)) :
    approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 74] b)
      (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e l / weighted_sum_eval_linear_recurrence_and_polynomial_bounds e l') := by
  have hs0 : triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 ≠ 0 := hE.ne_zero_of_equiv.1
  have hcard : (Finset.univ : Finset (Fin (quadratic_in_m_t g d))).card ≤ G^[i + 71] b := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact hG.up (iterated_bound_growth_diophantine_approximation_bounds_5 hG hgb hd) (by omega)
  have hw : ∀ l'' : Fin (quadratic_in_m_t g d) → Fin (c' + 1),
      approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 71 + 1] b)
        (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e l'' / triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) := by
    intro l''
    have hsum : weighted_sum_eval_linear_recurrence_and_polynomial_bounds e l'' / triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0 = ∑ a, ((l'' a : ℕ) : X.K) * (e a / triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la 0) := by
      simp only [weighted_sum_eval_linear_recurrence_and_polynomial_bounds, Finset.sum_div, mul_div_assoc]
    rw [hsum]
    refine approximable_by_bounded_polys.finsum_x hG hcard fun a _ => ?_
    have hl : ((l'' a : ℕ)) ≤ G^[i + 70] b :=
      hG.up ((Nat.lt_succ_iff.mp (l'' a).isLt).trans hc') (by omega)
    exact approximable_by_bounded_polys.mul hG (approximable_by_bounded_polys.natCast hl)
      (good_polynomial_condition_diophantine_approximation_bounds_5.indexed_family_bound_at_iterate hG hg hgb hd hc he hE a)
  rw [← div_div_div_cancel_right₀ hs0 (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e l) (weighted_sum_eval_linear_recurrence_and_polynomial_bounds e l')]
  exact approximable_by_bounded_polys.up hG (approximable_by_bounded_polys.div_at_succ hG (hw l) (hw l')) (by omega)

theorem good_polynomial_condition_diophantine_approximation_bounds_5.relation_holds_for_first_component {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c' + 1)) :
    approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 74] b)
      (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) :=
  good_polynomial_condition_diophantine_approximation_bounds_5.ratio_bound_at_iterate hG hg hgb hd hc he hE hc' (la' 1) (la' 0)

theorem good_polynomial_condition_diophantine_approximation_bounds_5.relation_holds_for_second_component {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c' + 1)) :
    approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 74] b)
      (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) :=
  good_polynomial_condition_diophantine_approximation_bounds_5.ratio_bound_at_iterate hG hg hgb hd hc he hE hc' (la' 2) (la' 0)

end geometric_setup_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
