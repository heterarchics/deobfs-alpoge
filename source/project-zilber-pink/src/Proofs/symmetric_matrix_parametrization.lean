import Proofs.spectral_sum_symmetry
import Proofs.directional_derivative_vanishing

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds.analysis_matrix_tools
open matrix_quadratic_form_bounds Finset Matrix Complex Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper)
open scoped ContDiff
variable {g : ℕ}

def is_symm_matrix (τ : triplet_structure g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν

variable {ψ : upper_triangle_function g → upper_triangle_function g} {T : (bound_predicate g → ℝ) → upper_triangle_function g}

theorem psi_analytic_and_bounded (hs : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (q_nonneg g : ℝ) ^ 4) fun v => ψ v p) {v : upper_triangle_function g} (boolean_component_weight : v ∈ divisibility_structure g) :
    AnalyticAt ℂ ψ v ∧ ‖ψ v‖ ≤ 1 / (q_nonneg g : ℝ) ^ 4 ∧ ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ :=
  ⟨AnalyticAt.pi fun p => (hs p v boolean_component_weight).1, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (hs p v boolean_component_weight).2.1,
    fun Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
      rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v boolean_component_weight).1.differentiableAt]
      exact ((hs p v boolean_component_weight).2.2 Δ).trans (bound_uniform boolean_component_weight (norm_nonneg _) (norm_le_pi_norm Δ))⟩

theorem fixed_point_uniqueness_analysis_matrix_tools (hs : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (q_nonneg g : ℝ) ^ 4) fun v => ψ v p) {t : bound_predicate g → ℝ} {u v : upper_triangle_function g} (hu : u ∈ divisibility_structure g)
    (boolean_component_weight : v ∈ divisibility_structure g) (h1 : u + ψ u = reindexed_product_function t) (h2 : v + ψ v = reindexed_product_function t) : u = v := by
  have square_cubic_bound := (lower_bound g).2.2.2
  have triangular_action_conditions : (0 : ℝ) < q_nonneg g := by linarith
  have e0 : 0 < 1 / (q_nonneg g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (q_nonneg g : ℝ) ^ 3 = q_nonneg g * (1 / (q_nonneg g : ℝ) ^ 4) := by field_simp
  obtain ⟨τ, hτ⟩ := action_preserves_membership (R := divisibility_structure g) (ψ := ψ) (ρ := 1 / (q_nonneg g : ℝ) ^ 3) (by positivity) fun v boolean_component_weight =>
    ⟨(psi_analytic_and_bounded hs boolean_component_weight).1, (psi_analytic_and_bounded hs boolean_component_weight).2.1.trans (by rw [e1]; nlinarith), (psi_analytic_and_bounded hs boolean_component_weight).2.2⟩
  have k := (hτ (reindexed_product_function t) fun v boolean_component_weight => (close_to_implies_psd_and_diag_bound boolean_component_weight).1).2.2.2
  exact (k u hu h1).symm.trans (k v boolean_component_weight h2)

theorem surjectivity_onto_symm_matrices (hs : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (q_nonneg g : ℝ) ^ 4) fun v => ψ v p)
    (lie_algebra_padic_definitions : ∀ t, T t ∈ divisibility_structure g ∧ T t + ψ (T t) = reindexed_product_function t) {p : triplet_structure g} (hp : is_symm_matrix p) : ∃ t, sym (T t) = p := by
  obtain ⟨-, shift_two, degree_triple, square_cubic_bound⟩ := lower_bound g
  have triangular_action_conditions : (0 : ℝ) < q_nonneg g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ q_nonneg g := by nlinarith
  have e0 : 0 < 1 / (q_nonneg g : ℝ) ^ 4 := by positivity
  have e2 : (q_nonneg g : ℝ) ^ 2 * ((q_nonneg g : ℝ) ^ 2 * (1 / (q_nonneg g : ℝ) ^ 4)) = 1 := by field_simp
  obtain ⟨s1, s2, ν, d, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩ := hp
  have sp : sym (restrict_upper p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => sym_eq_v_of_le _ h) fun h =>
    (sym_symm_analysis_matrix_tools _ i j).trans ((sym_eq_v_of_le _ h).trans (s1.apply i j))
  have u : good_action_structure ν := ⟨a1, a2, fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
  have y0_in_domain_X : ∀ i j, tail_2 (restrict_upper p) i j = gram_matrix_analysis_matrix_tools ν d i j := fun i j => by
    rw [tail_2, sp, ← transpose_diagonal_matrix_entry_formula, ← a7]; rfl
  have p_adic_prime_nonzero := cholesky_exact u a_le_t_minus_invR_times_J_with_Q fun i j _ => y0_in_domain_X i j
  obtain ⟨t0, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := existence_of_interpolant (Y := tail_2 (restrict_upper p)) (η := 0) (fun q => (restrict_upper p q).re)
    (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six (fun i => by linarith [a_le_t_minus_invR_times_J_with_Q i]) fun i j h => by simp [p_adic_prime_nonzero i j h]
  have e := eq_of_re_im bound_iterated card_le_two_pow_T
  have mk_ring_element_from_cd : restrict_upper p ∈ divisibility_structure g := (close_to_implies_psd_and_diag_bound (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
  have submatrix_2 := (psi_analytic_and_bounded hs mk_ring_element_from_cd).2.1
  have nb : restrict_upper p + ψ (restrict_upper p) ∈ closedBall (reindexed_product_function t0) (1 / (q_nonneg g : ℝ) ^ 4) := by
    rw [e, mem_closedBall, dist_self_add_left]; exact submatrix_2
  have dl : ∀ i, 16 * (q_nonneg g * (1 / (q_nonneg g : ℝ) ^ 4)) ≤ d i := fun i => by
    have := (mv_poly_has_growth_bound t0).one i
    simp only [k_leq_R_bound, p_adic_prime_nonzero i i le_rfl, a1, mul_one] at this
    refine le_of_mul_le_mul_left ?_ triangular_action_conditions
    have k : 0 < (q_nonneg g : ℝ) ^ 2 * (1 / (q_nonneg g : ℝ) ^ 4) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right cN (a_le_t_minus_invR_times_J_with_Q i).le, mul_le_mul_of_nonneg_right (show 4 ≤ (q_nonneg g : ℝ) ^ 2 by nlinarith) k.le]
  have η := mul_le_mul_of_nonneg_right shift_two e0.le
  obtain ⟨t, c1, -, abs_le_one_cases⟩ := existence_of_interpolant (Y := tail_2 (restrict_upper p + ψ (restrict_upper p))) (fun q => ((restrict_upper p + ψ (restrict_upper p)) q).re) (fun q => by
      have matrix_right_inverse := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans submatrix_2)
      have matrix_left_inverse : 1 / (q_nonneg g : ℝ) ^ 4 < 1 / 4 := one_div_lt_one_div_of_lt four_pos
        (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
      rw [Pi.add_apply, add_re]
      exact (abs_add_le _ _).trans_lt (by linarith [show |(restrict_upper p q).re| ≤ 3 / 4 from s2 _ _])) a1 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six dl
    fun i j h => (cholesky_approximation_bound u dl (by positivity) e0.le (fun i j h => by rw [← y0_in_domain_X, ← card_le_two_pow_T i j h]; exact closedBall_entry_bound nb i j)
      (η.trans (by linarith [mul_pos triangular_action_conditions e0])) i j h).trans η
  exact ⟨t, (congrArg sym (fixed_point_uniqueness_analysis_matrix_tools hs (lie_algebra_padic_definitions t).1 mk_ring_element_from_cd (lie_algebra_padic_definitions t).2 (eq_of_re_im c1 abs_le_one_cases).symm)).trans sp⟩

theorem t_map_fderiv_injective (hs : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (q_nonneg g : ℝ) ^ 4) fun v => ψ v p) (kernel_structure_data_valuation_integrality_spectral : ContDiff ℝ ω T)
    (lie_algebra_padic_definitions : ∀ t, T t ∈ divisibility_structure g ∧ T t + ψ (T t) = reindexed_product_function t) (t : bound_predicate g → ℝ) : Function.Injective (fderiv ℝ T t) := by
  refine (injective_iff_map_eq_zero _).2 fun ξ h => vanishing_derivative_implies_zero_direction (t := t) fun p => ?_
  have d := kernel_structure_data_valuation_integrality_spectral.differentiable (by simp) t
  have c := chain_rule_complex_real (psi_analytic_and_bounded hs (lie_algebra_padic_definitions t).1).1.differentiableAt d ξ
  have k := (d.hasFDerivAt.fun_add c.1.hasFDerivAt).hasLineDerivAt ξ
  rw [ContinuousLinearMap.add_apply, c.2, h, map_zero, add_zero, funext fun t => (lie_algebra_padic_definitions t).2] at k
  exact hasDerivAt_pi.1 k p

theorem jacobson_property_holds {δ : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g} (hs : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (q_nonneg g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ divisibility_structure g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (bound_predicate g → ℝ) → upper_triangle_function g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ divisibility_structure g ∧ T t + ψ (T t) = reindexed_product_function t) ∧
      (∀ p, is_symm_matrix p → ∃ t, sym (T t) = p) ∧ (∀ t, Function.Injective (fderiv ℝ T t)) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => reindexed_product_function t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (off_diag_param p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (nonunit_iff_valuation_lt_one i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (exp_decay_factor (k + 1)) t ξ| ≤ Λ) → perturbation_weight (T t) (fderiv ℝ T t ξ) ≤ (q_nonneg g : ℝ) ^ 7 * Λ :=
  let ⟨T, kernel_structure_data_valuation_integrality_spectral, lie_algebra_padic_definitions, _, subsequence_convergence, topologically_nilpotent_approx⟩ := unit_avoidance_subset hs hd
  ⟨T, kernel_structure_data_valuation_integrality_spectral, lie_algebra_padic_definitions, fun _ => surjectivity_onto_symm_matrices hs lie_algebra_padic_definitions, t_map_fderiv_injective hs kernel_structure_data_valuation_integrality_spectral lie_algebra_padic_definitions, subsequence_convergence, topologically_nilpotent_approx⟩

end approximation_growth_bounds.analysis_matrix_tools
