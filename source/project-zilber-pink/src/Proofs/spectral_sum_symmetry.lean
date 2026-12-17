import Proofs.schmidt_subspace_approximation
import Proofs.analytic_inverse_fn
import Proofs.analytic_derivative_tools

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds.analysis_matrix_tools
open matrix_quadratic_form_bounds Finset Matrix Complex Metric zero_count_main.A
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym restrict_upper)
open matrix_quadratic_form_bounds.N (reduced_triangular_form_membership)
open scoped ContDiff
variable {g : ℕ}

theorem lower_bound (g : ℕ) : 4 * ((g + 1 : ℝ) ^ (g + 1) * 4 ^ g) ^ 2 ≤ q_nonneg g ∧ (7 * g + 1 : ℝ) ^ g ≤ q_nonneg g ∧
    4 * ((g + 1 : ℝ) * 4 ^ g) ≤ q_nonneg g ∧ (16 : ℝ) ≤ q_nonneg g := by
  have h1 : 4 * ((g + 1) * 4 ^ g) ≤ q_nonneg g := le_trans (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _
    (Nat.le_self_pow (Nat.succ_ne_zero g) _)).trans (Nat.le_self_pow two_ne_zero _))) (theta_ratio_finset g).1
  have h2 : 2 ^ 4 ≤ q_nonneg g := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : _ ≤ q_nonneg g := (theta_ratio_finset g).1
  have h4 : _ ≤ q_nonneg g := (theta_ratio_finset g).2
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem sym_eq_v_of_le (v : upper_triangle_function g) {i j : Fin g} (h : i ≤ j) : sym v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem sym_symm_analysis_matrix_tools (v : upper_triangle_function g) (i j : Fin g) : sym v i j = sym v j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [sym_eq_v_of_le v h.le]; symm; exact dif_neg h.not_ge
  · rfl
  · rw [sym_eq_v_of_le v h.le]; exact dif_neg h.not_ge

theorem sym_exists_pair (i j : Fin g) : ∃ p, ∀ v : upper_triangle_function g, sym v i j = v p :=
  (le_total i j).elim (fun h => ⟨_, fun v => sym_eq_v_of_le v h⟩) fun h => ⟨_, fun v => (sym_symm_analysis_matrix_tools v i j).trans (sym_eq_v_of_le v h)⟩

theorem re_eq (t : bound_predicate g → ℝ) (p : finset_inr_univ g) : (reindexed_product_function t p).re = off_diag_param p t := by simp [reindexed_product_function]
theorem im_eq (t : bound_predicate g → ℝ) (p : finset_inr_univ g) : (reindexed_product_function t p).im = point_y_coordinate p.1.1 p.1.2 t := by simp [reindexed_product_function]

theorem eq_of_re_im {t : bound_predicate g → ℝ} {u : upper_triangle_function g} (h1 : ∀ p, off_diag_param p t = (u p).re) (h2 : ∀ i j, i ≤ j → point_y_coordinate i j t = tail_2 u i j) : reindexed_product_function t = u :=
  funext fun p => Complex.ext ((re_eq t p).trans (h1 p)) ((im_eq t p).trans ((h2 _ _ p.2).trans (congrArg im (sym_eq_v_of_le u p.2))))

theorem closedBall_entry_bound {t : bound_predicate g → ℝ} {v : upper_triangle_function g} {ρ : ℝ} (h : v ∈ closedBall (reindexed_product_function t) ρ) (i j : Fin g) : |tail_2 v i j - point_y_coordinate i j t| ≤ ρ := by
  wlog l : i ≤ j generalizing i j
  · have := this j i (le_of_not_ge l)
    rwa [tail_2, sym_symm_analysis_matrix_tools, point_y_coordinate, gram_matrix_symmetric] at this
  rw [tail_2, sym_eq_v_of_le v l, ← im_eq t ⟨(i, j), l⟩, ← sub_im]
  exact (abs_im_le_norm _).trans ((norm_le_pi_norm (v - reindexed_product_function t) _).trans (mem_closedBall_iff_norm.1 h))

theorem close_to_implies_psd_and_diag_bound {t : bound_predicate g → ℝ} {v : upper_triangle_function g} (h : v ∈ closedBall (reindexed_product_function t) (1 / (q_nonneg g : ℝ) ^ 3)) :
    v ∈ divisibility_structure g ∧ ∀ i, indicator_vec i t ≤ 2 * tail_2 v i i := by
  obtain ⟨a, b, c, d⟩ := Z_satisfies_relation (Y := tail_2 v) (teichm_ller_lift t) (one_le_pow₀ (by norm_num)) (mv_poly_has_growth_bound t) (lower_bound g).1 (closedBall_entry_bound h)
  refine ⟨⟨b, c, d, fun p => ?_⟩, a⟩
  have h1 := (abs_re_le_norm _).trans ((norm_le_pi_norm (v - reindexed_product_function t) p).trans (mem_closedBall_iff_norm.1 h))
  have h2 : 1 / (q_nonneg g : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith [(lower_bound g).2.2.2])) (by positivity)
  rw [Pi.sub_apply, sub_re, re_eq] at h1
  linarith [abs_sub_abs_le_abs_sub (v p).re (off_diag_param p t), show |off_diag_param p t| < 1 from scaled_arctan_bounded _]

theorem bound_by_min_diag {v Δ : upper_triangle_function g} {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p : finset_inr_univ g, ‖Δ p‖ ≤ a * min (tail_2 v p.1.1 p.1.1) (tail_2 v p.1.2 p.1.2) ^ 2) :
    perturbation_weight v Δ ≤ (q_nonneg g : ℝ) ^ 2 / 2 * a := by
  refine (sum_le_card_nsmul _ _ a fun p _ => div_le_of_le_mul₀ (sq_nonneg _) a0 (h p)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (index_set_cardinality_bound g)).trans ?_) a0
  have h1 := (lower_bound g).2.2.1
  have h2 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have h4 : 4 * (g : ℝ) ≤ q_nonneg g := by nlinarith
  push_cast
  nlinarith

theorem bound_uniform {v Δ : upper_triangle_function g} (boolean_component_weight : v ∈ divisibility_structure g) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p, ‖Δ p‖ ≤ a) : 1 / (q_nonneg g : ℝ) ^ 4 * perturbation_weight v Δ ≤ 1 / 2 * a := by
  have triangular_action_conditions : (0 : ℝ) < q_nonneg g := by linarith [(lower_bound g).2.2.2]
  refine (mul_le_mul_of_nonneg_left (bound_by_min_diag (a := a * (q_nonneg g : ℝ) ^ 2) (by positivity) fun p => (h p).trans ?_)
    (by positivity)).trans_eq (by field_simp)
  rw [mul_assoc, ← mul_pow, mul_min_of_nonneg _ _ triangular_action_conditions.le]
  exact le_mul_of_one_le_right a0 (one_le_pow₀ (le_min (boolean_component_weight.1 _).le (boolean_component_weight.1 _).le))

theorem contDiff_2 (p : finset_inr_univ g) : ContDiff ℝ ω fun t => reindexed_product_function t p :=
  contDiff_of_re_im (by simp only [re_eq]; exact member_implies_contdiff (approximation_property_and_smoothness g).2 (power_bound_by_prime_power (scaled_in_ideal_level_one (.inl p))))
    (by simp only [im_eq]; exact member_implies_contdiff (approximation_property_and_smoothness g).2 (sub_2 (List.subset_append_right _ (pade_approximation_main g)) (character_in_algebra_cube p.1.1 p.1.2)))

theorem unit_avoidance_subset {ψ : upper_triangle_function g → upper_triangle_function g} {δ : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g} (hs : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (q_nonneg g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ divisibility_structure g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (bound_predicate g → ℝ) → upper_triangle_function g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ divisibility_structure g ∧ T t + ψ (T t) = reindexed_product_function t) ∧
      (∀ p, reduced_triangular_form_membership p → ∃ t, sym (T t) = p) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => reindexed_product_function t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (off_diag_param p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (nonunit_iff_valuation_lt_one i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (exp_decay_factor (k + 1)) t ξ| ≤ Λ) → perturbation_weight (T t) (fderiv ℝ T t ξ) ≤ (q_nonneg g : ℝ) ^ 7 * Λ := by
  obtain ⟨-, shift_two, degree_triple, square_cubic_bound⟩ := lower_bound g
  have triangular_action_conditions : (0 : ℝ) < q_nonneg g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ q_nonneg g := by nlinarith
  have exponent_q_P : 3 * (g : ℝ) + 1 ≤ q_nonneg g := by nlinarith
  have e0 : 0 < 1 / (q_nonneg g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (q_nonneg g : ℝ) ^ 3 = q_nonneg g * (1 / (q_nonneg g : ℝ) ^ 4) := by field_simp
  have e2 : (q_nonneg g : ℝ) ^ 2 * ((q_nonneg g : ℝ) ^ 2 * (1 / (q_nonneg g : ℝ) ^ 4)) = 1 := by field_simp
  have analytic : ∀ v ∈ divisibility_structure g, AnalyticAt ℂ ψ v := fun v boolean_component_weight => AnalyticAt.pi fun p => (hs p v boolean_component_weight).1
  have dp : ∀ v ∈ divisibility_structure g, ∀ Δ p, ‖fderiv ℂ ψ v Δ p‖ ≤ 1 / (q_nonneg g : ℝ) ^ 4 * perturbation_weight v Δ := fun v boolean_component_weight Δ p => by
    rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v boolean_component_weight).1.differentiableAt]
    exact (hs p v boolean_component_weight).2.2 Δ
  have hf : ∀ v ∈ divisibility_structure g, ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ := fun v boolean_component_weight Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun p => (dp v boolean_component_weight Δ p).trans (bound_uniform boolean_component_weight (norm_nonneg _) (norm_le_pi_norm Δ))
  have submatrix_2 : ∀ v ∈ divisibility_structure g, ‖ψ v‖ ≤ 1 / (q_nonneg g : ℝ) ^ 4 := fun v boolean_component_weight => (pi_norm_le_iff_of_nonneg e0.le).2 fun p => (hs p v boolean_component_weight).2.1
  obtain ⟨τ, hτ⟩ := action_preserves_membership (R := divisibility_structure g) (ψ := ψ) (ρ := 1 / (q_nonneg g : ℝ) ^ 3) (by positivity) fun v boolean_component_weight =>
    ⟨analytic v boolean_component_weight, (submatrix_2 v boolean_component_weight).trans (by rw [e1]; nlinarith), hf v boolean_component_weight⟩
  replace hτ := fun t => hτ (reindexed_product_function t) fun v boolean_component_weight => (close_to_implies_psd_and_diag_bound boolean_component_weight).1
  have property_B_monotone_in_R : ContDiff ℝ ω (reindexed_product_function (g := g)) := contDiff_pi.2 contDiff_2
  have kernel_structure_data_valuation_integrality_spectral := contDiff_composition_analytic (fun t => (hτ t).1) property_B_monotone_in_R
  have lie_algebra_padic_definitions := fun t => close_to_implies_psd_and_diag_bound (hτ t).2.1
  have key : ∀ t ξ, fderiv ℝ (fun t => τ (reindexed_product_function t)) t ξ + fderiv ℂ ψ (τ (reindexed_product_function t)) (fderiv ℝ (fun t => τ (reindexed_product_function t)) t ξ) =
      fun k => fderiv ℝ (fun t => reindexed_product_function t k) t ξ := fun t ξ => by
    have d := kernel_structure_data_valuation_integrality_spectral.differentiable (by simp) t
    have c := chain_rule_complex_real (T := fun t => τ (reindexed_product_function t)) (analytic _ (lie_algebra_padic_definitions t).1).differentiableAt d ξ
    rw [← c.2, ← ContinuousLinearMap.add_apply, ← fderiv_fun_add d c.1, funext fun t => (hτ t).2.2.1,
      show fderiv ℝ (fun t => reindexed_product_function t) t = _ from fderiv_pi fun p => (contDiff_2 p).differentiable (by simp) t]
    rfl
  refine ⟨_, kernel_structure_data_valuation_integrality_spectral, fun t => ⟨(lie_algebra_padic_definitions t).1, (hτ t).2.2.1⟩, ?_, fun t ξ => injective_of_contractive_perturbation (hf _ (lie_algebra_padic_definitions t).1) ?_, fun t ξ Λ h_nonneg_13 h1 h2 h3 => ?_⟩
  · rintro p ⟨⟨s1, -⟩, s2, ν, d, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, iterate_ack_four_le_ack_six, a7⟩
    have sp : sym (restrict_upper p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => sym_eq_v_of_le _ h) fun h =>
      (sym_symm_analysis_matrix_tools _ i j).trans ((sym_eq_v_of_le _ h).trans (s1.apply i j))
    have u : good_action_structure ν := ⟨a1, a2, fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
    have y0_in_domain_X : ∀ i j, tail_2 (restrict_upper p) i j = gram_matrix_analysis_matrix_tools ν d i j := fun i j => by
      rw [tail_2, sp, ← transpose_diagonal_matrix_entry_formula, ← a7]; rfl
    have p_adic_prime_nonzero := cholesky_exact u a_le_t_minus_invR_times_J_with_Q fun i j _ => y0_in_domain_X i j
    obtain ⟨t0, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := existence_of_approximating_solution (Y := tail_2 (restrict_upper p)) (η := 0) (fun q => (restrict_upper p q).re)
      (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six (fun i => by linarith [a_le_t_minus_invR_times_J_with_Q i]) fun i j h => by simp [p_adic_prime_nonzero i j h]
    have e := eq_of_re_im bound_iterated card_le_two_pow_T
    have mk_ring_element_from_cd : restrict_upper p ∈ divisibility_structure g := (close_to_implies_psd_and_diag_bound (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
    have nb : restrict_upper p + ψ (restrict_upper p) ∈ closedBall (reindexed_product_function t0) (1 / (q_nonneg g : ℝ) ^ 4) := by
      rw [e, mem_closedBall, dist_self_add_left]; exact submatrix_2 _ mk_ring_element_from_cd
    have dl : ∀ i, 8 * (q_nonneg g * (1 / (q_nonneg g : ℝ) ^ 4)) ≤ d i := fun i => by
      have := (mv_poly_has_growth_bound t0).one i
      simp only [k_leq_R_bound, p_adic_prime_nonzero i i le_rfl, a1, mul_one] at this
      refine le_of_mul_le_mul_left ?_ triangular_action_conditions
      have k : 0 < (q_nonneg g : ℝ) ^ 2 * (1 / (q_nonneg g : ℝ) ^ 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right cN (a_le_t_minus_invR_times_J_with_Q i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (q_nonneg g : ℝ) ^ 2 by nlinarith) k.le]
    have η := mul_le_mul_of_nonneg_right shift_two e0.le
    obtain ⟨t, c1, -, abs_le_one_cases⟩ := existence_of_approximating_solution (Y := tail_2 (restrict_upper p + ψ (restrict_upper p))) (fun q => ((restrict_upper p + ψ (restrict_upper p)) q).re) (fun q => by
        have matrix_right_inverse := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans (submatrix_2 _ mk_ring_element_from_cd))
        have matrix_left_inverse : 1 / (q_nonneg g : ℝ) ^ 4 < 1 / 2 := one_div_lt_one_div_of_lt two_pos
          (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
        rw [Pi.add_apply, add_re]
        exact (abs_add_le _ _).trans_lt (by linarith [show |(restrict_upper p q).re| ≤ 1 / 2 from s2 _ _])) a1 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A iterate_ack_four_le_ack_six dl
      fun i j h => (cholesky_approximation_bound u dl (by positivity) e0.le (fun i j h => by rw [← y0_in_domain_X, ← card_le_two_pow_T i j h]; exact closedBall_entry_bound nb i j)
        (η.trans (by linarith [mul_pos triangular_action_conditions e0])) i j h).trans η
    exact ⟨t, (congrArg sym ((hτ t).2.2.2 _ mk_ring_element_from_cd (eq_of_re_im c1 abs_le_one_cases).symm)).trans sp⟩
  · rw [key, map_sum, ← sum_add_distrib]
    simp only [map_smul, ← smul_add, hd _ _ (lie_algebra_padic_definitions t).1]
    exact pi_eq_sum_univ' _
  · have k := key t ξ
    have w_is_grade_zero : ∀ Δ, 0 ≤ perturbation_weight (τ (reindexed_product_function t)) Δ := fun Δ => sum_nonneg fun _ _ => by positivity
    generalize fderiv ℝ (fun t => τ (reindexed_product_function t)) t ξ = Δ at k ⊢
    have matrix_right_inverse := bound_uniform (lie_algebra_padic_definitions t).1 (mul_nonneg e0.le (w_is_grade_zero Δ)) (dp _ (lie_algebra_padic_definitions t).1 Δ)
    have matrix_left_inverse : perturbation_weight (τ (reindexed_product_function t)) Δ ≤ perturbation_weight (τ (reindexed_product_function t)) (Δ + fderiv ℂ ψ (τ (reindexed_product_function t)) Δ) + perturbation_weight (τ (reindexed_product_function t)) (fderiv ℂ ψ (τ (reindexed_product_function t)) Δ) := by
      simp only [perturbation_weight, ← sum_add_distrib, ← add_div]
      exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (norm_le_add_norm_add _ _) (sq_nonneg _)
    have unit_shift_lemma := bound_by_min_diag (v := τ (reindexed_product_function t)) (Δ := fun k => fderiv ℝ (fun t => reindexed_product_function t k) t ξ) (a := (q_nonneg g : ℝ) ^ 5 * Λ)
      (by positivity) fun p => by
        have relation_monotone_zero_level : ∀ {f : zero_count_main.bracket_structure (bound_predicate g)} {D}, f ∈ zero_count_main.W (analytic_coordinate_subalgebra g) ^ D → DifferentiableAt ℝ f t := fun h =>
          ((member_implies_contdiff (approximation_property_and_smoothness g).2 h).differentiable (by simp)) t
        refine (fderiv_complex_sum_triangle (x := off_diag_param p) (relation_monotone_zero_level (power_bound_by_prime_power (scaled_in_ideal_level_one (.inl p)))) (relation_monotone_zero_level (sub_2 (List.subset_append_right _ (pade_approximation_main g))
          (character_in_algebra_cube p.1.1 p.1.2)))).trans ((add_le_add (h1 p) (fderiv_bound_analysis_matrix_tools h2 h3 _ _)).trans ?_)
        have g1 := (mv_poly_has_growth_bound t).one p.1.1
        have m : 4 ^ g * indicator_vec p.1.1 t ≤ (q_nonneg g : ℝ) ^ 2 * min (tail_2 (τ (reindexed_product_function t)) p.1.1 p.1.1) (tail_2 (τ (reindexed_product_function t)) p.1.2 p.1.2) := by
          have : ∀ j, p.1.1 ≤ j → 4 ^ g * indicator_vec p.1.1 t ≤ (q_nonneg g : ℝ) ^ 2 * tail_2 (τ (reindexed_product_function t)) j j := fun j hj => by
            have q_bracket_bound := mul_le_mul_of_nonneg_left ((mv_poly_has_growth_bound t).le _ j hj) (zero_le_one.trans c1)
            have pm_identity := mul_le_mul_of_nonneg_left ((lie_algebra_padic_definitions t).2 j) (sq_nonneg (q_nonneg g : ℝ))
            have ev_negation_identity := mul_le_mul_of_nonneg_right (show 2 * ((4 : ℝ) ^ g * 4 ^ g) ≤ (q_nonneg g : ℝ) ^ 2 by nlinarith) ((mv_poly_has_growth_bound t).pos j).le
            linarith
          rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
          exact le_min (this _ le_rfl) (this _ p.2)
        generalize 4 ^ g * indicator_vec p.1.1 t = A at g1 m ⊢
        generalize min (tail_2 (τ (reindexed_product_function t)) p.1.1 p.1.1) (tail_2 (τ (reindexed_product_function t)) p.1.2 p.1.2) = y at m ⊢
        have q_bracket_bound := mul_le_mul_of_nonneg_right (one_le_pow₀ g1 (n := 2)) h_nonneg_13
        have pm_identity := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans g1) m 2) h_nonneg_13
        have ev_negation_identity := mul_le_mul exponent_q_P pm_identity (by positivity) triangular_action_conditions.le
        linarith
    rw [k] at matrix_left_inverse
    rw [mul_left_comm] at matrix_right_inverse
    linarith [le_of_mul_le_mul_left matrix_right_inverse e0]

end approximation_growth_bounds.analysis_matrix_tools
