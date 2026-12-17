module
public import Proofs.measure_interpolation_bounds

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {X Y : saturation_set → ZMod (p ^ (m + 1))}
  (hE : proper_analytic_action_data (pair_height_add X Y))
include hE

theorem equality_of_constructions_on_agreement {x x' y y' : divisibility_structure W (m + 1)} (hx : ∀ E, proper_analytic_action_data E → x E = x' E)
    (hy : ∀ E, proper_analytic_action_data E → y E = y' E) : def_a x y X Y = def_a x' y' X Y ∧
      def_b x y X Y = def_b x' y' X Y ∧ ∀ s, def_c x y X Y s = def_c x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_3.1 hE
  simp [def_a, def_b, def_c, hx X hX, hx Y hY, hx _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (pairwise_indep_sum hE)).1, hy Y hY,
    fun c => hx _ (indep_pair_iff_probabilistic_independence_bounds_3.1 (cone_pairing_decomposition.independence_add_scalar_multiple hE c)).1]

variable [W.IsDense] (S : zeta_measure_structure D) {η l : ℝ}

theorem approximation_distance_bound_measure_interpolation_bounds_3 (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : holds_for_small_eta η l ⊆ support_interval p) :
    omega_comap p (three_point_finset p) (one_point_measure_def S (scaled_indicator η l) X Y) = omega_comap p (three_point_finset p) (select_good_mf S (scaled_indicator η l) X Y) ∧
      ∀ s : ZMod p, dist (limit_of_frobenius_twists p (three_point_finset p) (one_point_measure_def S (scaled_indicator η l) X Y) (proportional_entries_from p s))
        (fiber_measure_def S (scaled_indicator η l) X Y s) ^ 2 ≤ 2 * (η * l) ^ 2 * log_ratio_expr η := by
  obtain ⟨L⟩ := nonempty_lift_structure (D := D) h
  have G := fun j (hj : j ≤ m + 1) E (h_k_exists_3 : proper_analytic_action_data E) =>
    (S.g_homogeneous_in_gamma (property_of_transformed_function hI) (lo η l).toNNReal hj h_k_exists_3).trans
    (congrArg _ (S.link η l h hI L j _ (h_k_exists_3.comp (reduction_injective_probabilistic_independence_bounds hj))))
  obtain ⟨a, b, c⟩ := equality_of_constructions_on_agreement hE (fun E h_k_exists_3 => (G _ le_rfl E h_k_exists_3).trans (by
    rw [show truncated_composition_in_kernel p (m + 1) ∘ E = E from funext fun _ => reduction_at_n_is_identity _])) (G m m.le_succ)
  simpa only [one_point_measure_def, select_good_mf, fiber_measure_def, a, b, c] using partial_statement_truncated h L m hE

variable {ξ : linear_recurrence_and_polynomial_bounds p W.M} (s : ZMod p)

theorem weighted_lower_bound_with_test (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) (hI : holds_for_small_eta η l ⊆ support_interval p) {t : ℝ} (ht : 0 < t)
    (main_hypothesis_bundle_instance : t ≤ 1) (hη : η ≤ t ^ 2) (test : p_adic_norm_formula (omega_comap p (three_point_finset p) (one_point_measure_def S (scaled_indicator η l) X Y)) ^ 2 ≤
      fin_sum_inclusion (omega_comap p (three_point_finset p) (one_point_measure_def S (scaled_indicator η l) X Y)) ξ) :
    (8 * m + 5 - (12 * p_adic_norm_formula ξ + 8) * t) * inner_product_module_map_teichmuller p (scaled_indicator η l) (scaled_indicator η l) ≤
      fin_sum_inclusion (ξ.box_sum_over_finite_set (proportional_entries_from p s)) (fiber_measure_def S (scaled_indicator η l) X Y s) := by
  have n := (approximation_distance_bound_measure_interpolation_bounds_3 hE S h hI).2 s
  have e := sqrt_measure_lower_bound h ht main_hypothesis_bundle_instance hη
  have k := perturbation_inner_product_bound (u := ξ.box_sum_over_finite_set (proportional_entries_from p s)) (by
    rw [← limit_component_identity, matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3]; exact test.trans (matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.inner_product_monotone_under_evaluation _ _ _))
    ((le_abs_self _).trans (Real.abs_le_sqrt n))
  rw [matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3, norm_squared_measure_interpolation_bounds S hE ((property_of_transformed_function hI).smul _), Real.sq_sqrt ((sq_nonneg _).trans n)] at k
  nlinarith [mul_le_mul_of_nonneg_left e.1 (norm_nonneg_normed_cone_structure_3 ξ), e.2]

theorem open_set_volume_bound {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ support_interval p)
    (test : ∀ η l, probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l → holds_for_small_eta η l ⊆ U → p_adic_norm_formula (omega_comap p (three_point_finset p)
      (one_point_measure_def S (scaled_indicator η l) X Y)) ^ 2 ≤ fin_sum_inclusion (omega_comap p (three_point_finset p) (one_point_measure_def S (scaled_indicator η l) X Y)) ξ) :
    (8 * m + 5) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) ≤ fin_sum_inclusion (ξ.box_sum_over_finite_set (proportional_entries_from p s)) (fiber_measure_def S (indicator_nnreal_module_map_teichmuller U) X Y s) := by
  have growth_subalgebra := integrable_indicator_set hU.measurableSet hI
  have hm : (1 : ℝ) ≤ 8 * m + 5 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have c1 : 1 ≤ 12 * p_adic_norm_formula ξ + 8 := by linarith [norm_nonneg_normed_cone_structure_3 ξ]
  rw [← norm_squared_measure_interpolation_bounds S hE growth_subalgebra s]
  refine approximation_implies_norm_inequality (12 * p_adic_norm_formula ξ + 8) fun t ht main_hypothesis_bundle_instance => ?_
  obtain ⟨η, Λ, e, hΛ, hW, hd⟩ := open_set_approximation_module_map_teichmuller_3 S.prime_bound_3 hU hI (ε := t ^ 2 / (8 * m + 5)) (by positivity)
  have hI' := fun l hl => (hW l hl).trans hI
  have pf : ∀ l ∈ Λ, polynomial_function_family p (scaled_indicator η l) := fun l hl => (property_of_transformed_function (hI' l hl)).smul _
  refine ⟨fiber_measure_def S (∑ l ∈ Λ, scaled_indicator η l) X Y s,
    (lt_of_pow_lt_pow_left₀ 2 ht.le ?_).le.trans (le_mul_of_one_le_left ht.le c1), ?_⟩
  · rw [dist_comm, distance_squared S hE growth_subalgebra (polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 pf) s]
    exact (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq (by field_simp)
  · rw [norm_squared_measure_interpolation_bounds S hE (polynomial_function_family.height_sum_le_bounded_arithmetic_instances_3 pf), measure_sum_decomposition_measure_interpolation_bounds hΛ hI']
    have sum := (Finset.sum_le_sum fun l hl => weighted_lower_bound_with_test hE S s (hΛ.par l hl) (hI' l hl) ht main_hypothesis_bundle_instance
      (e.le.trans (div_le_self (sq_nonneg t) hm)) (test η l (hΛ.par l hl) (hW l hl))).trans
      (subadditivity_of_over S hE pf s _)
    rw [← Finset.mul_sum] at sum
    have P0 : 0 ≤ ∑ l ∈ Λ, inner_product_module_map_teichmuller p (scaled_indicator η l) (scaled_indicator η l) :=
      Finset.sum_nonneg fun l _ => MeasureTheory.integral_nonneg fun _ => by positivity
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans c1) ht.le) P0]

end entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
