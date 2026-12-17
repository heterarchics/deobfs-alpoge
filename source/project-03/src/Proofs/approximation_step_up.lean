module
public import Proofs.ratio_bound_iterated_value
public import Proofs.syzygy_existence_bound
public import Proofs.bounded_section_basis

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

private theorem iterated_growth_bounds_linear_recurrence_and_polynomial_bounds {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g k i b : ℕ} (hgb : g ≤ G^[i] b) (hk : k ≤ G^[i] b) :
    8 * g - 8 ≤ G^[i + 5] b ∧ k * (8 * g - 8) ≤ G^[i + 5] b ∧ k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b ∧
      (k * (8 * g - 8) ^ 2 + 1) * (8 * g - 8) ≤ G^[i + 7] b := by
  have z_sub_x_ne_zero : 8 * g ≤ G^[i + 3] b := hG.dual_scalar_mul_le (hG.iterate_bound_1000 (by norm_num)) (hG.up hgb (by omega))
  have h_m_bound_2 : 8 * g - 8 ≤ G^[i + 3] b := hG.norm_sub_le_of_le_padic_norm_bounds_and_embeddings z_sub_x_ne_zero
  have degree_le_2 : k * (8 * g - 8) ≤ G^[i + 4] b := hG.dual_scalar_mul_le (hG.up hk (by omega)) h_m_bound_2
  have hsq : (8 * g - 8) ^ 2 ≤ G^[i + 4] b := hG.two_pow_q_le_C h_m_bound_2 (hG.iterate_bound_1000 (i := i + 1) (by norm_num))
  have main_result_q_submodule_and_formal_series : k * (8 * g - 8) ^ 2 ≤ G^[i + 5] b := hG.dual_scalar_mul_le (hG.up hk (by omega)) hsq
  have h1 : k * (8 * g - 8) ^ 2 + 1 ≤ G^[i + 6] b := hG.iterate_succ_strict_growth main_result_q_submodule_and_formal_series
  exact ⟨hG.up h_m_bound_2 (by omega), hG.up degree_le_2 (by omega), main_result_q_submodule_and_formal_series, hG.dual_scalar_mul_le h1 (hG.up h_m_bound_2 (by omega))⟩

private theorem approximation_step_up {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [Algebra F K]
    {J : ℝ} {x y u v : K} {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {m b D n : ℕ}
    (hu : approximable_by_bounded_polys F J x y (G^[m] b) u) (boolean_component_weight : approximable_by_bounded_polys F J x y (G^[m] b) v)
    (hD : D ≤ G^[m] b) (hn : n ≤ G^[m] b) (t : Fin (D + 1) × Fin n) :
    approximable_by_bounded_polys F J x y (G^[m + 2] b) (monomial_pair_value D n u v t) := by
  unfold monomial_pair_value
  split_ifs
  · exact approximable_by_bounded_polys.mul hG (approximable_by_bounded_polys.pow hG hu ((Nat.lt_succ_iff.1 t.1.isLt).trans hD))
      (approximable_by_bounded_polys.pow hG boolean_component_weight (t.2.isLt.le.trans hn))
  · exact approximable_by_bounded_polys.zero_2

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d c : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {J : ℝ} {e : Fin (quadratic_in_m_t g d) → X.K}
  {la : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}

theorem membership_with_approximation.orbit_sum_scaling_identity (hG : good_function_structure_probabilistic_independence_bounds G) {ι : Type*} [Fintype ι] {k : ℕ} {t : ι → X.F} {f : ι → X.K}
    (hι : Nat.card ι ≤ G^[i] b) (ht : ∀ a, (make_size_from_height_scaled X.F J).size (t a) ≤ G^[i] b)
    (hf : ∀ a, X.membership_with_approximation J e la k (G^[i] b) (f a)) :
    X.membership_with_approximation J e la k (G^[i + 2] b) (∑ a, t a • f a) := by
  refine ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hf a).mem, ?_⟩
  rw [Finset.sum_div]
  simp only [smul_div_assoc]
  exact approximable_by_bounded_polys.orbit_sum_scaling_identity hG hι ht fun a => (hf a).small

variable (hG : good_function_structure_probabilistic_independence_bounds G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.bounded_generation_structure J e)
  (hE : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la E)
include hG hg hgb hd hc he hE

theorem good_polynomial_condition_diophantine_approximation_bounds_5.approximation_from_polynomial_diophantine_approximation_bounds_5 {la' : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (h_k_exists_2 : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la' E') {k : ℕ} (hk : k ≤ G^[i] b) (t : index_type_g_k g k) :
    approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 106] b)
      (elem_construction e la la' E E' k t) := by
  obtain ⟨z_sub_x_ne_zero, degree_le_2, main_result_q_submodule_and_formal_series, -⟩ := iterated_growth_bounds_linear_recurrence_and_polynomial_bounds hG hgb hk
  rcases t with t | t
  · have hx : approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 5] b)
        (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) := approximable_by_bounded_polys.left hG (i := i + 4)
    have hy : approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 5] b)
        (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) := approximable_by_bounded_polys.right hG (i := i + 4)
    have hm := approximation_step_up hG hx hy main_result_q_submodule_and_formal_series z_sub_x_ne_zero t
    have hP : (make_size_from_height_scaled X.F J).half_module.size (derivative E) ≤ G^[i + 34] b :=
      (make_size_from_height_scaled X.F J).poly_height_instance.derivative_size_bound hG (good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_iterated_map hG hg hgb hd hc he hE)
    have hq : approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 34] b)
        (aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (derivative E)) := approximable_by_bounded_polys.eval hP
    have hq' := approximable_by_bounded_polys.pow hG hq (hG.up degree_le_2 (by omega))
    have hm' : approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 34 + 1] b)
        (monomial_pair_value _ _ (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) t) :=
      hm.mono (hG.lift_iterate_monotone (by omega) le_rfl)
    have log_height_division_bound := approximable_by_bounded_polys.div_at_succ hG hm' hq'
    simp only [elem_construction, Sum.elim_inl]
    exact log_height_division_bound.mono (hG.lift_iterate_monotone (by omega) le_rfl)
  · have hx := good_polynomial_condition_diophantine_approximation_bounds_5.relation_holds_for_first_component hG hg hgb hd hc he hE hc la'
    have hy := good_polynomial_condition_diophantine_approximation_bounds_5.relation_holds_for_second_component hG hg hgb hd hc he hE hc la'
    have hm := approximation_step_up hG hx hy (hG.up main_result_q_submodule_and_formal_series (by omega)) (hG.up z_sub_x_ne_zero (by omega)) t
    have hr := good_polynomial_condition_diophantine_approximation_bounds_5.ratio_bound_with_iterated_bound hG hg hgb hd hc he hE hc la'
    have hr' := approximable_by_bounded_polys.pow hG hr (hG.up hk (by omega))
    have hP : (make_size_from_height_scaled X.F J).half_module.size (derivative E') ≤ G^[i + 74] b :=
      hG.up ((make_size_from_height_scaled X.F J).poly_height_instance.derivative_size_bound hG (good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_iterated_map hG hg hgb hd hc he h_k_exists_2)) (by omega)
    have hq := approximable_by_bounded_polys.approx_aevalAeval hG hx hy hP
    have hq' := approximable_by_bounded_polys.pow hG hq (hG.up degree_le_2 (by omega))
    have hm' : approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 100 + 1] b)
        (monomial_pair_value _ _ (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) t) :=
      hm.mono (hG.lift_iterate_monotone (by omega) le_rfl)
    have h_m_le_n := approximable_by_bounded_polys.mul hG hm' hr'
    have hq'' : approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 101 + 1] b)
        ((Polynomial.aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (derivative E')) ^
          (k * (8 * g - 8))) := hq'.mono (hG.lift_iterate_monotone (by omega) le_rfl)
    have log_height_division_bound := approximable_by_bounded_polys.div_at_succ hG h_m_le_n hq''
    simp only [elem_construction, Sum.elim_inr]
    exact (approximable_by_bounded_polys.int_neg_primrec log_height_division_bound).mono (hG.lift_iterate_monotone (by omega) le_rfl)

theorem good_polynomial_condition_diophantine_approximation_bounds_5.linear_independent_approximation {la' : Fin 3 → Fin (quadratic_in_m_t g d) → Fin (c + 1)} {E' : X.F[X][Y]}
    (h_k_exists_2 : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la' E') (hcov : X.locally_factorable e la la' E E') {k : ℕ} (hk₂ : 2 ≤ k) (hk : k ≤ G^[i] b) :
    ∃ f : Fin ((2 * k - 1) * (g - 1)) → X.K, (∀ a, X.membership_with_approximation J e la k (G^[i + 140] b) (f a)) ∧
      LinearIndependent X.F f ∧ Submodule.span X.F (Set.range f) = X.core_K_indexed k := by
  obtain ⟨-, -, -, hcard⟩ := iterated_growth_bounds_linear_recurrence_and_polynomial_bounds hG hgb hk
  have hf := fun t => good_polynomial_condition_diophantine_approximation_bounds_5.approximation_from_polynomial_diophantine_approximation_bounds_5 hG hg hgb hd hc he hE h_k_exists_2 hk t
  have h_trans : (make_size_from_height_scaled X.F J).half_module.size E ≤ G^[i + 106] b :=
    hG.up (good_polynomial_condition_diophantine_approximation_bounds_5.size_bound_iterated_map hG hg hgb hd hc he hE) (by omega)
  have h_antidiag_card_bound : Nat.card (index_type_g_k g k) ≤ G^[i + 106] b := by
    rw [Nat.card_eq_fintype_card]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.norm_add_le_of_le_padic_norm_bounds_and_embeddings hcard hcard) (by omega)
  obtain ⟨z, hz, hrel⟩ := transcendental_pair_structure.syzygy_existence_bound hG hE.poly_c_g_satisfies_condition h_trans
    (u := elem_construction e la la' E E' k) h_antidiag_card_bound hf
  have hα : Nat.card (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ≤ G^[i + 106 + 22] b := by
    rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact hG.up hcard (by omega)
  have hw : ∀ a, approximable_by_bounded_polys X.F J (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (G^[i + 106 + 22 + 2] b)
      (∑ t, z a (Sum.inl t) • elem_construction e la la' E E' k (Sum.inl t)) := fun a =>
    approximable_by_bounded_polys.orbit_sum_scaling_identity hG hα (fun t => hz a (Sum.inl t))
      fun t => (hf (Sum.inl t)).mono (hG.lift_iterate_monotone (by omega) le_rfl)
  set u : index_type_g_k g k → X.K := fun a => (∑ t, z a (Sum.inl t) • elem_construction e la la' E E' k (Sum.inl t)) *
    dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) ^ k with hu
  have construction_bound : Submodule.span X.F (Set.range u) = X.core_K_indexed k := span_eq_2 hg hE h_k_exists_2 hcov (by omega) z hrel
  obtain ⟨congruence_vanishing_with_moment_data, hli, homogeneous_submodule_as_span⟩ := finite_span_independent_subset u (r := (2 * k - 1) * (g - 1)) (by
    rw [construction_bound, power_submodule_rank_formula (hx := X.transcendental) (hn := hk₂) (hg := by rw [X.different_exponent_formula]; exact hg),
      X.different_exponent_formula])
  have hD : dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) ^ k ≠ 0 := pow_ne_zero _ hE.ne_zero_of_equiv.2.2
  refine ⟨u ∘ congruence_vanishing_with_moment_data, fun a => ⟨?_, ?_⟩, hli, homogeneous_submodule_as_span.trans construction_bound⟩
  · rw [← construction_bound, ← homogeneous_submodule_as_span]
    exact Submodule.subset_span ⟨a, rfl⟩
  · simp only [Function.comp_apply, hu, mul_div_cancel_right₀ _ hD]
    exact (hw (congruence_vanishing_with_moment_data a)).mono (hG.lift_iterate_monotone (by omega) le_rfl)

end geometric_setup_linear_recurrence_and_polynomial_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
