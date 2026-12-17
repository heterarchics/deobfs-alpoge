import Proofs.normalized_height_bound

namespace bounded_height_framework.valuation_dichotomy_main.Field
open MvPolynomial bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main NumberField Height Module

theorem ring_hom_commutes_field_height_bounds {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) (c : Fin 4 → Fin 3 → ℤ) (x y : R) (k : Fin 4) :
    i (linear_2 c 1 x y k) = linear_2 c 1 (i x) (i y) k := by simp [linear_2]

theorem aeval_map_eq_zero {R S : Type} [CommRing R] [CommRing S] (i : R →+* S) {Ψ : MvPolynomial (Fin 2) ℤ} {x y : R}
    (h : aeval ![x, y] Ψ = 0) : aeval ![i x, i y] Ψ = 0 := by
  have := congrArg i.toIntAlgHom h
  rw [map_zero, comp_aeval_apply] at this
  convert this using 3
  ext k; fin_cases k <;> rfl

theorem polynomial_inequality_bound_field_height_bounds {n J : ℕ} (hn : 3 ≤ n) : 2 * (J + polynomial_seventh_power_bound n) ^ 6 + (J + polynomial_seventh_power_bound n) ^ 3 + polynomial_seventh_power_bound n + (3 * n + 2) + 20 ≤ (J + polynomial_seventh_power_bound n) ^ 7 := by
  have a : 9 * n ≤ polynomial_seventh_power_bound n := Nat.le_self_pow (by norm_num) _
  have b : J + polynomial_seventh_power_bound n ≤ (J + polynomial_seventh_power_bound n) ^ 6 := Nat.le_self_pow (by norm_num) _
  have c : (J + polynomial_seventh_power_bound n) ^ 3 ≤ (J + polynomial_seventh_power_bound n) ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have d : (J + polynomial_seventh_power_bound n) ^ 6 * 6 ≤ (J + polynomial_seventh_power_bound n) ^ 7 := Nat.mul_le_mul_left _ (by omega)
  omega

theorem main_theorem_conditional_field_height_bounds : field_long_implication := by
  intro e C G G' A hT hL morphism_evaluation_at_points hC hU h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero eval_sum_result hd_one_one h12 F _ _ s p
  refine or_iff_not_imp_left.2 fun no => ?_
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have base_valuation : 0 ≤ four_point_valuation_sum s := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have sh := h2 F (e 3)
  have degree_triple : 3 ≤ (e 3 + 3) ^ 3 := (Nat.le_add_left 3 _).trans (Nat.le_self_pow (by norm_num) _)
  generalize (e 3 + 3) ^ 3 = n at sh degree_triple ⊢
  have prime_ideal_divisibility_tools : (5 : ℝ) ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by exact_mod_cast (by unfold quadratic_growth_bound_diophantine_approximation_framework_3; omega : 5 ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n)
  have num : (2 * (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 6 + (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 3 + polynomial_seventh_power_bound n + (3 * n + 2) + 20 : ℝ) ≤ (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 7 := by
    exact_mod_cast polynomial_inequality_bound_field_height_bounds degree_triple
  unfold bound
  generalize hS : ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (finrank ℚ F * g_of_n_fourth_power_product G n + 1)).sup fun p =>
    A p.1 (param_b_n_k_exp n) p.2 (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n)) = S
  suffices h : logHeight s ≤ 2 * quadratic_growth_bound_diophantine_approximation_framework_3 n * four_point_valuation_sum s + (5 * C 3 (finrank ℚ F) + finrank ℚ F * (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n * S *
      (1 + G' (finrank ℚ F * g_of_n_fourth_power_product G n) * (1 + g_of_n_fourth_power_product G n)))) * (1 + Real.log |(discr F : ℝ)|) +
      finrank ℚ F * (2 * (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 6 + (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 3 + polynomial_seventh_power_bound n + (3 * n + 2) + 20) by
    have a := mul_le_mul_of_nonneg_left num d0.le
    have b : (0 : ℝ) ≤ finrank ℚ F * (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 7 * Real.log |(discr F : ℝ)| := by positivity
    push_cast; linarith
  have p1 : (0 : ℝ) ≤ C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by positivity
  have p2 : (0 : ℝ) ≤ finrank ℚ F * (quadratic_growth_bound_diophantine_approximation_framework_3 n * S * (1 + G' (finrank ℚ F * g_of_n_fourth_power_product G n) * (1 + g_of_n_fourth_power_product G n))) *
    (1 + Real.log |(discr F : ℝ)|) := by positivity
  have two_pow_le_ack_three : (0 : ℝ) ≤ finrank ℚ F * (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 6 := by positivity
  have pow_four_le_two_pow : (0 : ℝ) ≤ finrank ℚ F * (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 3 := by positivity
  have primrec2_const_second : (0 : ℝ) ≤ finrank ℚ F * polynomial_seventh_power_bound n := by positivity
  have hecke_Hv_satisfies_condition : (0 : ℝ) ≤ finrank ℚ F * n := by positivity
  have prime_bound := mul_le_mul_of_nonneg_right prime_ideal_divisibility_tools base_valuation
  obtain ⟨H, H0, hH, hs⟩ | h := h1 e C hT F s p
  swap
  · linarith
  obtain ⟨Ψ, c, b, x, y, fr⟩ := sh H s H0 hH hs p
  obtain ⟨f, char_coeff_map_range, color_branch_selection⟩ := h3 F n Ψ c s b x y fr
  obtain ⟨c1, c2⟩ := h12 F n Ψ c s b x y fr
  have hx : logHeight₁ x = finrank ℚ F * ht x := (mul_div_cancel₀ _ d0.ne').symm
  by_cases z : Polynomial.aeval x f = 0
  · have := mul_le_mul_of_nonneg_left (c2 f char_coeff_map_range z) d0.le
    linarith
  obtain ⟨r, hr, Φ, hΦ, part⟩ := h4 F n Ψ c s b x y fr f char_coeff_map_range color_branch_selection
  obtain ⟨E, _, _, weight_function_algebraic_independence_transformed_family, r', -, Φ', diagonalize_cover_result, cert⟩ := z_sub_x_ne_zero F n Ψ c s b x y fr G f morphism_evaluation_at_points char_coeff_map_range ⟨r, hr, Φ, hΦ, fun j => by
    obtain ⟨L, _, _, X, Y, P⟩ := part j
    refine reduction_coordinate_height_dichotomy _ _ _ _ L X Y P ((h5 _ _ _ _ L X Y P).resolve_right fun o => no ?_)
    have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
    refine h7 F n Ψ c s b x y fr (AlgebraicClosure L) (algebraMap L _ X) (algebraMap L _ Y)
      ((transcendental_algebraMap_iff (algebraMap L _).injective).2 (P.field.2.1.of_tower_top ℚ))
      (aeval_map_eq_zero _ ?_) (funext (ring_hom_commutes_field_height_bounds (algebraMap L (AlgebraicClosure L)) c X Y) ▸ o)
    rw [← aeval_map_algebraMap ℂ, algebraMap_int_eq, ← hΦ, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) P.field.2.2.2.1⟩
  obtain ⟨M, _, _, i, i', sM⟩ := hC _ F E (Nat.mul_le_mul_left _ weight_function_algebraic_independence_transformed_family.1)
  have quadratic_form_expr : Frame n Ψ c (i ∘ s) (i b) (i x) (i y) := ⟨fr.size, fr.irreducible_of_monic_mod_maximal, fr.inf, fr.sum, fr.surjective_cover,
    ⟨⟨by simp only [Function.comp_apply, ← map_sum, p.1, map_zero], fun k => (map_ne_zero i).2 (p.2.1 k),
      fun j k h => by simpa only [Function.comp_apply, ← map_add] using (map_ne_zero i).2 (p.2.2 j k h)⟩,
      fun k => by rw [Function.comp_apply, fr.point.2.1, map_mul, ring_hom_commutes_field_height_bounds], aeval_map_eq_zero i fr.point.2.2⟩⟩
  obtain ⟨j, -, hj⟩ : ∃ j ∈ Finset.univ, eval ![i x, i y] (map i' (Φ' j)) = 0 := by
    rw [← Finset.prod_eq_zero_iff, ← map_prod, ← map_prod, diagonalize_cover_result, map_map, eval_map,
      RingHom.ext_int (i'.comp _) (algebraMap ℤ M)]
    exact quadratic_form_expr.point.2.2
  have shifted_embedding_minus : Polynomial.aeval (i x) f ≠ 0 := by
    rw [show Polynomial.aeval (i x) f = i (Polynomial.aeval x f) from Polynomial.aeval_algHom_apply i.toIntAlgHom x f]
    exact (map_ne_zero i).2 z
  have monomial_weight := hd_one_one M n Ψ c _ _ _ _ quadratic_form_expr (g_of_n_fourth_power_product G n) f _ char_coeff_map_range hj (h_sub_ne_zero n c f E M i' _ _ _ (fun q hq => (hU E M i' q).trans_le
    ((div_le_self (zero_le_logHeight₁ q) (by exact_mod_cast finrank_pos)).trans hq)) (cert j)) shifted_embedding_minus
  have ae : Polynomial.aeval (i x) (f.map (Int.castRingHom ℚ)) = Polynomial.aeval (i x) f :=
    Polynomial.aeval_map_algebraMap ℚ _ f
  have ln := hL f char_coeff_map_range.1 (param_b_n_k_exp n) _ (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n) char_coeff_map_range.2.2 M rfl (i x) (ae ▸ shifted_embedding_minus)
  rw [ae, Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)] at ln
  rw [hU F M i x] at monomial_weight ln
  rcases monomial_weight with monomial_weight | monomial_weight
  · have := mul_le_mul_of_nonneg_left monomial_weight d0.le
    linarith
  have iterated_schwartz_lemma_alg_closed : 0 ≤ Real.log |(discr M : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero M))
  have a1 : (A f.natDegree (param_b_n_k_exp n) (finrank ℚ M) (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n) : ℝ) * (1 + Real.log |(discr M : ℝ)|) ≤
      S * ((1 + G' (finrank ℚ F * g_of_n_fourth_power_product G n) * (1 + g_of_n_fourth_power_product G n)) * (1 + Real.log |(discr F : ℝ)|)) := by
    refine mul_le_mul (Nat.cast_le.2 (hS ▸ Finset.le_sup (f := fun p : ℕ × ℕ => A p.1 (param_b_n_k_exp n) p.2 (2 * quadratic_growth_bound_diophantine_approximation_framework_3 n))
      (b := (f.natDegree, finrank ℚ M)) (Finset.mem_product.2 ⟨Finset.mem_range_succ_iff.2 char_coeff_map_range.2.1,
        Finset.mem_range_succ_iff.2 sM.1⟩))) ?_ (by positivity) (by positivity)
    have g : (0 : ℝ) ≤ G' (finrank ℚ F * g_of_n_fourth_power_product G n) := by positivity
    have a := mul_le_mul_of_nonneg_left weight_function_algebraic_independence_transformed_family.2 g
    have b : (0 : ℝ) ≤ G' (finrank ℚ F * g_of_n_fourth_power_product G n) * g_of_n_fourth_power_product G n * Real.log |(discr F : ℝ)| := by positivity
    have := sM.2
    linarith
  have valuation_bound_submodule : (0 : ℝ) ≤ quadratic_growth_bound_diophantine_approximation_framework_3 n := by positivity
  have a2 := mul_le_mul_of_nonneg_left (ln.trans (add_le_add le_rfl a1)) valuation_bound_submodule
  have a3 := mul_le_mul_of_nonneg_left (eval_sum_result F M i s p.2.1) valuation_bound_submodule
  have a_le_t_minus_invR_times_J_with_Q : (quadratic_growth_bound_diophantine_approximation_framework_3 n : ℝ) * (1 / (((2 * quadratic_growth_bound_diophantine_approximation_framework_3 n : ℕ) : ℝ) + 1)) * ht x ≤ 1 / 2 * ht x :=
    mul_le_mul_of_nonneg_right (by rw [mul_one_div, div_le_iff₀ (by positivity)]; push_cast; linarith)
      (div_nonneg (zero_le_logHeight₁ x) d0.le)
  rw [mul_div_assoc, mul_div_assoc] at monomial_weight
  have ackermann_bound_by_A : ht x ≤ 2 * (quadratic_growth_bound_diophantine_approximation_framework_3 n * (four_point_valuation_sum s / finrank ℚ F)) + 2 * (g_of_n_fourth_power_product G n + polynomial_seventh_power_bound n) ^ 6 + 2 * (quadratic_growth_bound_diophantine_approximation_framework_3 n * (S *
      ((1 + G' (finrank ℚ F * g_of_n_fourth_power_product G n) * (1 + g_of_n_fourth_power_product G n)) * (1 + Real.log |(discr F : ℝ)|)))) := by linarith
  have iterate_ack_four_le_ack_six := mul_le_mul_of_nonneg_left ackermann_bound_by_A d0.le
  have a7 : finrank ℚ F * (quadratic_growth_bound_diophantine_approximation_framework_3 n * (four_point_valuation_sum s / finrank ℚ F)) = quadratic_growth_bound_diophantine_approximation_framework_3 n * four_point_valuation_sum s := by field_simp
  linarith

end bounded_height_framework.valuation_dichotomy_main.Field
