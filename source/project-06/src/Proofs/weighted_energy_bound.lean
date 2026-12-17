module
public import Proofs.measure_interpolation

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
open normed_smul_metric_space probabilistic_independence_bounds
variable {p m : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W} {X Y : product_finite_type → ZMod (p ^ (m + 1))}
  (hE : uniform_random_variable (shifted_pair X Y))
include hE

theorem evaluation_congruence {x x' y y' : modular_function_space W (m + 1)} (hx : ∀ E, uniform_random_variable E → x E = x' E) (hy : ∀ E, uniform_random_variable E → y E = y' E) :
    def_a x y X Y = def_a x' y' X Y ∧ def_b x y X Y = def_b x' y' X Y ∧ ∀ s, def_c x y X Y s = def_c x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := indep_pair_iff_probabilistic_independence_bounds_2.1 hE
  have hS := (indep_pair_iff_probabilistic_independence_bounds_2.1 (pointwise_sum_is_sum_free hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [def_a, def_a, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [def_b, def_b, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [def_c, def_c, hx X hX, hx Y hY, hy Y hY, hx _ (indep_pair_iff_probabilistic_independence_bounds_2.1 (cone_pairing_decomposition.independent_add_multiple hE _)).1]

variable [W.IsDense] (S : zeta_function_structure D) {η l : ℝ}

theorem approximation_distance_bound_measure_interpolation_bounds_2 (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hI : shift_join η l ⊆ support_interval p) :
    limit_under_at_top_construction p (three_point_finset p) (one_point_measure_def S (pairing_map η l) X Y) = limit_under_at_top_construction p (three_point_finset p) (choose_good_lift S (pairing_map η l) X Y) ∧
      ∀ s : ZMod p, dist (limit_of_frobenius_twists p (three_point_finset p) (one_point_measure_def S (pairing_map η l) X Y) (onepoint_embedding_zmodp_to_k p s)) (fiber_measure_def S (pairing_map η l) X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * eval_option_pl_u η := by
  obtain ⟨L⟩ := sorted_enumeration_exists (D := D) h
  have top : ∀ E, uniform_random_variable E → S.G (pairing_map η l) (m + 1) (m + 1) E = modular_function_space.mul (lo η l).toNNReal (L.G (m + 1)) E :=
    fun E hE => by rw [S.g_homogeneous (integrable_charfunc hI) _ le_rfl hE, S.S_G_at_top_equals_S_Z, S.link η l h hI L _ E hE]
  have low : ∀ E, uniform_random_variable E → S.G (pairing_map η l) (m + 1) m E = modular_function_space.mul (lo η l).toNNReal ((L.G m).up (m + 1)) E :=
    fun E hE => (S.g_homogeneous (integrable_charfunc hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (lift_map_is_injective m.le_succ))))
  obtain ⟨eA, eB, eval_at_point_derivation_wronskian_galois_invariance⟩ := evaluation_congruence hE top low
  simp only [one_point_measure_def, choose_good_lift, fiber_measure_def, eA, eB, eval_at_point_derivation_wronskian_galois_invariance]
  exact main_inequality h L m hE

variable {ξ : linear_recurrence_and_polynomial_bounds p W.M} (s : ZMod p)

theorem weighted_energy_lower_bound (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (hI : shift_join η l ⊆ support_interval p) {t : ℝ} (ht : 0 < t) (height_eq_one_when_in_ring : t ≤ 1) (hη : η ≤ t ^ 2)
    (test : poly_resultant (limit_under_at_top_construction p (three_point_finset p) (one_point_measure_def S (pairing_map η l) X Y)) ^ 2 ≤ inner_product_form (limit_under_at_top_construction p (three_point_finset p) (one_point_measure_def S (pairing_map η l) X Y)) ξ) :
    (8 * m + 5 - (12 * poly_resultant ξ + 8) * t) * inner_product_module_map_teichmuller p (pairing_map η l) (pairing_map η l) ≤
      inner_product_form (ξ.ef (onepoint_embedding_zmodp_to_k p s)) (fiber_measure_def S (pairing_map η l) X Y s) := by
  have fib := test.trans (matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.inner_product_monotone_under_evaluation _ _ (onepoint_embedding_zmodp_to_k p s))
  rw [invariant_under_point p _ _ (onepoint_embedding_zmodp_to_k p s), eval_at_point_probabilistic_independence_bounds] at fib
  have of_target := (approximation_distance_bound_measure_interpolation_bounds_2 hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := measure_lower_bound_with_sqrt h ht height_eq_one_when_in_ring hη
  have key := approximate_inner_product_lower_bound fib le_rfl (y := fiber_measure_def S (pairing_map η l) X Y s)
  rw [self_pairing_formula S hE ((integrable_charfunc hI).smul _), matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.evaluation_preserves_invariant_martingale_evaluation_projection_properties_3] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le of_target).trans e₁) (norm_nonneg_normed_cone_structure_2 ξ)
  linarith

theorem main_inequality_bound_measure_interpolation_bounds {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ support_interval p)
    (test : ∀ η l, probabilistic_independence_bounds.sieve_parameter_conditions p η l → shift_join η l ⊆ U →
      poly_resultant (limit_under_at_top_construction p (three_point_finset p) (one_point_measure_def S (pairing_map η l) X Y)) ^ 2 ≤ inner_product_form (limit_under_at_top_construction p (three_point_finset p) (one_point_measure_def S (pairing_map η l) X Y)) ξ) :
    (8 * m + 5) * inner_product_module_map_teichmuller p (indicator_nnreal_module_map_teichmuller U) (indicator_nnreal_module_map_teichmuller U) ≤ inner_product_form (ξ.ef (onepoint_embedding_zmodp_to_k p s)) (fiber_measure_def S (indicator_nnreal_module_map_teichmuller U) X Y s) := by
  have pf := integrable_indicator_set hU.measurableSet hI
  have one : (1 : ℝ) ≤ 8 * m + 5 := by linarith [m.cast_nonneg (α := ℝ)]
  have h_k_witness := norm_nonneg_normed_cone_structure_2 ξ
  rw [← self_pairing_formula S hE pf s]
  refine limit_approximation_inequality (8 * m + 5 + (12 * poly_resultant ξ + 8)) fun t ht height_eq_one_when_in_ring => ?_
  obtain ⟨η, Λ, hη, union_of_intervals, sub, of_target⟩ := open_set_approximation_module_map_teichmuller_2 S.prime_bound hU hI (pow_pos ht 2)
  have height_sum_bound_valuation_gauss_sum_transcendence : ∀ l ∈ Λ, approximation_transfer_3 p (pairing_map η l) := fun l hl => (integrable_charfunc ((sub l hl).trans hI)).smul _
  refine ⟨fiber_measure_def S (∑ l ∈ Λ, pairing_map η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8 * m + 5) * t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, distance_squared_formula_measure_interpolation_bounds S hE pf (approximation_transfer_3.eval_finset_sum_valuation_height_bounds_5 height_sum_bound_valuation_gauss_sum_transcendence), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) of_target.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => weighted_energy_lower_bound hE S s (union_of_intervals.par l hl) ((sub l hl).trans hI) ht height_eq_one_when_in_ring hη.le
      (test η l (union_of_intervals.par l hl) (sub l hl))).trans (subadditivity_of_pairing S hE height_sum_bound_valuation_gauss_sum_transcendence s _)
    rw [← Finset.mul_sum, ← measure_sum_self_product union_of_intervals fun l hl => (sub l hl).trans hI] at sum
    rw [self_pairing_formula S hE (approximation_transfer_3.eval_finset_sum_valuation_height_bounds_5 height_sum_bound_valuation_gauss_sum_transcendence), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have : 0 ≤ (12 * poly_resultant ξ + 8) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8 * m + 5 : ℝ)) ht.le]

end entropy_decomposition_determinant.module_map_teichmuller.norm_interpolation_bounds
