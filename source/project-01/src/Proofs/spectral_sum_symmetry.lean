import Proofs.schmidt_subspace_approximation
import Proofs.analytic_inverse_fn
import Proofs.analytic_derivative_tools

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace approximation_growth_bounds.analysis_matrix_tools
open matrix_quadratic_form_bounds Finset Matrix Complex Metric zero_count_main.A
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function finset_inr_univ sym main_result_3_2)
open matrix_quadratic_form_bounds.N (reduced_triangular_form_membership)
open scoped ContDiff
variable {g : ℕ}

theorem lower_bound (g : ℕ) : 4 * ((g + 1 : ℝ) ^ (g + 1) * 4 ^ g) ^ 2 ≤ not_of_pred g ∧ (7 * g + 1 : ℝ) ^ g ≤ not_of_pred g ∧
    4 * ((g + 1 : ℝ) * 4 ^ g) ≤ not_of_pred g ∧ (16 : ℝ) ≤ not_of_pred g := by
  have h1 : 4 * ((g + 1) * 4 ^ g) ≤ not_of_pred g := le_trans (Nat.mul_le_mul_left 4 ((Nat.mul_le_mul_right _
    (Nat.le_self_pow (Nat.succ_ne_zero g) _)).trans (Nat.le_self_pow two_ne_zero _))) (exists_d0_n0_bound g).1
  have h2 : 2 ^ 4 ≤ not_of_pred g := Nat.pow_le_pow_right two_pos (by nlinarith)
  have h3 : _ ≤ not_of_pred g := (exists_d0_n0_bound g).1
  have h4 : _ ≤ not_of_pred g := (exists_d0_n0_bound g).2
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h4, by exact_mod_cast h1, by exact_mod_cast h2⟩

theorem sym_eq_v_of_le (v : upper_triangle_function g) {i j : Fin g} (h : i ≤ j) : sym v i j = v ⟨(i, j), h⟩ := dif_pos h

theorem sym_symm_analysis_matrix_tools (v : upper_triangle_function g) (i j : Fin g) : sym v i j = sym v j i := by
  rcases lt_trichotomy i j with h | rfl | h
  · rw [sym_eq_v_of_le v h.le]; symm; exact dif_neg h.not_ge
  · rfl
  · rw [sym_eq_v_of_le v h.le]; exact dif_neg h.not_ge

theorem sym_exists_pair (i j : Fin g) : ∃ p, ∀ v : upper_triangle_function g, sym v i j = v p :=
  (le_total i j).elim (fun h => ⟨_, fun v => sym_eq_v_of_le v h⟩) fun h => ⟨_, fun v => (sym_symm_analysis_matrix_tools v i j).trans (sym_eq_v_of_le v h)⟩

theorem re_eq (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) (p : finset_inr_univ g) : (sign_of_bool t p).re = off_diag_param p t := by simp [sign_of_bool]
theorem im_eq (t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) (p : finset_inr_univ g) : (sign_of_bool t p).im = point_y_coordinate p.1.1 p.1.2 t := by simp [sign_of_bool]

theorem eq_of_re_im {t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ} {u : upper_triangle_function g} (h1 : ∀ p, off_diag_param p t = (u p).re) (h2 : ∀ i j, i ≤ j → point_y_coordinate i j t = tail_2 u i j) : sign_of_bool t = u :=
  funext fun p => Complex.ext ((re_eq t p).trans (h1 p)) ((im_eq t p).trans ((h2 _ _ p.2).trans (congrArg im (sym_eq_v_of_le u p.2))))

theorem closedBall_entry_bound {t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ} {v : upper_triangle_function g} {ρ : ℝ} (h : v ∈ closedBall (sign_of_bool t) ρ) (i j : Fin g) : |tail_2 v i j - point_y_coordinate i j t| ≤ ρ := by
  wlog l : i ≤ j generalizing i j
  · have := this j i (le_of_not_ge l)
    rwa [tail_2, sym_symm_analysis_matrix_tools, point_y_coordinate, gram_matrix_symmetric] at this
  rw [tail_2, sym_eq_v_of_le v l, ← im_eq t ⟨(i, j), l⟩, ← sub_im]
  exact (abs_im_le_norm _).trans ((norm_le_pi_norm (v - sign_of_bool t) _).trans (mem_closedBall_iff_norm.1 h))

theorem close_to_implies_psd_and_diag_bound {t : low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ} {v : upper_triangle_function g} (h : v ∈ closedBall (sign_of_bool t) (1 / (not_of_pred g : ℝ) ^ 3)) :
    v ∈ reduction_structure_residue_map_module_structure g ∧ ∀ i, exponent_phase i t ≤ 2 * tail_2 v i i := by
  obtain ⟨a, b, c, d⟩ := of_target (Y := tail_2 v) (teichm_ller_lift t) (one_le_pow₀ (by norm_num)) (summable_partial_products t) (lower_bound g).1 (closedBall_entry_bound h)
  refine ⟨⟨b, c, d, fun p => ?_⟩, a⟩
  have h1 := (abs_re_le_norm _).trans ((norm_le_pi_norm (v - sign_of_bool t) p).trans (mem_closedBall_iff_norm.1 h))
  have h2 : 1 / (not_of_pred g : ℝ) ^ 3 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith [(lower_bound g).2.2.2])) (by positivity)
  rw [Pi.sub_apply, sub_re, re_eq] at h1
  linarith [abs_sub_abs_le_abs_sub (v p).re (off_diag_param p t), show |off_diag_param p t| < 1 from scaled_arctan_bounded _]

theorem bound_by_min_diag {v Δ : upper_triangle_function g} {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p : finset_inr_univ g, ‖Δ p‖ ≤ a * min (tail_2 v p.1.1 p.1.1) (tail_2 v p.1.2 p.1.2) ^ 2) :
    perturbation_weight v Δ ≤ (not_of_pred g : ℝ) ^ 2 / 2 * a := by
  refine (sum_le_card_nsmul _ _ a fun p _ => div_le_of_le_mul₀ (sq_nonneg _) a0 (h p)).trans ?_
  rw [nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ((Nat.cast_le.2 (index_set_cardinality_bound g)).trans ?_) a0
  have h1 := (lower_bound g).2.2.1
  have h2 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have h3 : (0 : ℝ) ≤ g := g.cast_nonneg
  have h4 : 4 * (g : ℝ) ≤ not_of_pred g := by nlinarith
  push_cast
  nlinarith

theorem bound_uniform {v Δ : upper_triangle_function g} (ratio_le_sum_cross : v ∈ reduction_structure_residue_map_module_structure g) {a : ℝ} (a0 : 0 ≤ a) (h : ∀ p, ‖Δ p‖ ≤ a) : 1 / (not_of_pred g : ℝ) ^ 4 * perturbation_weight v Δ ≤ 1 / 2 * a := by
  have theta_nonvanishing_bound : (0 : ℝ) < not_of_pred g := by linarith [(lower_bound g).2.2.2]
  refine (mul_le_mul_of_nonneg_left (bound_by_min_diag (a := a * (not_of_pred g : ℝ) ^ 2) (by positivity) fun p => (h p).trans ?_)
    (by positivity)).trans_eq (by field_simp)
  rw [mul_assoc, ← mul_pow, mul_min_of_nonneg _ _ theta_nonvanishing_bound.le]
  exact le_mul_of_one_le_right a0 (one_le_pow₀ (le_min (ratio_le_sum_cross.1 _).le (ratio_le_sum_cross.1 _).le))

theorem contDiff_2 (p : finset_inr_univ g) : ContDiff ℝ ω fun t => sign_of_bool t p :=
  contDiff_of_re_im (by simp only [re_eq]; exact member_implies_contdiff (approximation_property_and_smoothness g).2 (power_bound_by_prime_power (scaled_in_ideal_level_one (.inl p))))
    (by simp only [im_eq]; exact member_implies_contdiff (approximation_property_and_smoothness g).2 (sub_2 (List.subset_append_right _ (pade_approximation_main g)) (character_in_algebra_cube p.1.1 p.1.2)))

theorem implies_loc {ψ : upper_triangle_function g → upper_triangle_function g} {δ : finset_inr_univ g → upper_triangle_function g → upper_triangle_function g} (hs : ∀ p, bounded_degree_condition_witness_weighted_valuation (fun _ => 1 / (not_of_pred g : ℝ) ^ 4) fun v => ψ v p)
    (hd : ∀ k, ∀ v ∈ reduction_structure_residue_map_module_structure g, δ k v + fderiv ℂ ψ v (δ k v) = Pi.single k 1) :
    ∃ T : (low_rank_decomposition_circuit_complexity_encoding_3 g → ℝ) → upper_triangle_function g, ContDiff ℝ ω T ∧ (∀ t, T t ∈ reduction_structure_residue_map_module_structure g ∧ T t + ψ (T t) = sign_of_bool t) ∧
      (∀ p, reduced_triangular_form_membership p → ∃ t, sym (T t) = p) ∧
      (∀ t ξ, fderiv ℝ T t ξ = ∑ k, fderiv ℝ (fun t => sign_of_bool t k) t ξ • δ k (T t)) ∧
      ∀ t ξ Λ, 0 ≤ Λ → (∀ p, |fderiv ℝ (off_diag_param p) t ξ| ≤ Λ) → (∀ i j, |fderiv ℝ (nonunit_iff_has_zero i j) t ξ| ≤ Λ) →
        (∀ k : Fin g, |fderiv ℝ (e_anticommutation (k + 1)) t ξ| ≤ Λ) → perturbation_weight (T t) (fderiv ℝ T t ξ) ≤ (not_of_pred g : ℝ) ^ 7 * Λ := by
  obtain ⟨-, real_combined_power_bound, degree_triple, square_cubic_bound⟩ := lower_bound g
  have theta_nonvanishing_bound : (0 : ℝ) < not_of_pred g := by linarith
  have c1 : (1 : ℝ) ≤ 4 ^ g := one_le_pow₀ (by norm_num)
  have g_at_base : (0 : ℝ) ≤ g := g.cast_nonneg
  have cN : 4 * (4 : ℝ) ^ g ≤ not_of_pred g := by nlinarith
  have exponent_q_P : 3 * (g : ℝ) + 1 ≤ not_of_pred g := by nlinarith
  have e0 : 0 < 1 / (not_of_pred g : ℝ) ^ 4 := by positivity
  have e1 : 1 / (not_of_pred g : ℝ) ^ 3 = not_of_pred g * (1 / (not_of_pred g : ℝ) ^ 4) := by field_simp
  have e2 : (not_of_pred g : ℝ) ^ 2 * ((not_of_pred g : ℝ) ^ 2 * (1 / (not_of_pred g : ℝ) ^ 4)) = 1 := by field_simp
  have and_of_pred : ∀ v ∈ reduction_structure_residue_map_module_structure g, AnalyticAt ℂ ψ v := fun v ratio_le_sum_cross => AnalyticAt.pi fun p => (hs p v ratio_le_sum_cross).1
  have dp : ∀ v ∈ reduction_structure_residue_map_module_structure g, ∀ Δ p, ‖fderiv ℂ ψ v Δ p‖ ≤ 1 / (not_of_pred g : ℝ) ^ 4 * perturbation_weight v Δ := fun v ratio_le_sum_cross Δ p => by
    rw [show fderiv ℂ ψ v = _ from fderiv_pi fun p => (hs p v ratio_le_sum_cross).1.differentiableAt]
    exact (hs p v ratio_le_sum_cross).2.2 Δ
  have hf : ∀ v ∈ reduction_structure_residue_map_module_structure g, ∀ Δ, ‖fderiv ℂ ψ v Δ‖ ≤ 1 / 2 * ‖Δ‖ := fun v ratio_le_sum_cross Δ => (pi_norm_le_iff_of_nonneg (by positivity)).2
    fun p => (dp v ratio_le_sum_cross Δ p).trans (bound_uniform ratio_le_sum_cross (norm_nonneg _) (norm_le_pi_norm Δ))
  have sum_is_type_fn : ∀ v ∈ reduction_structure_residue_map_module_structure g, ‖ψ v‖ ≤ 1 / (not_of_pred g : ℝ) ^ 4 := fun v ratio_le_sum_cross => (pi_norm_le_iff_of_nonneg e0.le).2 fun p => (hs p v ratio_le_sum_cross).2.1
  obtain ⟨τ, hτ⟩ := inv_2 (R := reduction_structure_residue_map_module_structure g) (ψ := ψ) (ρ := 1 / (not_of_pred g : ℝ) ^ 3) (by positivity) fun v ratio_le_sum_cross =>
    ⟨and_of_pred v ratio_le_sum_cross, (sum_is_type_fn v ratio_le_sum_cross).trans (by rw [e1]; nlinarith), hf v ratio_le_sum_cross⟩
  replace hτ := fun t => hτ (sign_of_bool t) fun v ratio_le_sum_cross => (close_to_implies_psd_and_diag_bound ratio_le_sum_cross).1
  have multi_index_sub_add_single : ContDiff ℝ ω (sign_of_bool (g := g)) := contDiff_pi.2 contDiff_2
  have domain_equiv_transfer := contDiff_composition_analytic (fun t => (hτ t).1) multi_index_sub_add_single
  have lie_algebra_padic_definitions := fun t => close_to_implies_psd_and_diag_bound (hτ t).2.1
  have key : ∀ t ξ, fderiv ℝ (fun t => τ (sign_of_bool t)) t ξ + fderiv ℂ ψ (τ (sign_of_bool t)) (fderiv ℝ (fun t => τ (sign_of_bool t)) t ξ) =
      fun k => fderiv ℝ (fun t => sign_of_bool t k) t ξ := fun t ξ => by
    have d := domain_equiv_transfer.differentiable (by simp) t
    have c := chain_rule_complex_real (T := fun t => τ (sign_of_bool t)) (and_of_pred _ (lie_algebra_padic_definitions t).1).differentiableAt d ξ
    rw [← c.2, ← ContinuousLinearMap.add_apply, ← fderiv_fun_add d c.1, funext fun t => (hτ t).2.2.1,
      show fderiv ℝ (fun t => sign_of_bool t) t = _ from fderiv_pi fun p => (contDiff_2 p).differentiable (by simp) t]
    rfl
  refine ⟨_, domain_equiv_transfer, fun t => ⟨(lie_algebra_padic_definitions t).1, (hτ t).2.2.1⟩, ?_, fun t ξ => injective_of_contractive_perturbation (hf _ (lie_algebra_padic_definitions t).1) ?_, fun t ξ Λ h_nonneg_9 h1 h2 h3 => ?_⟩
  · rintro p ⟨⟨s1, -⟩, s2, ν, d, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, iterated_double_bound_ackermann_five, iterate_ack_four_le_ack_six, a7⟩
    have sp : sym (main_result_3_2 p) = p := Matrix.ext fun i j => (le_total i j).elim (fun h => sym_eq_v_of_le _ h) fun h =>
      (sym_symm_analysis_matrix_tools _ i j).trans ((sym_eq_v_of_le _ h).trans (s1.apply i j))
    have u : is_orthonormal_triangular ν := ⟨a1, a2, fun i j => by
      rcases lt_trichotomy i j with h | rfl | h
      exacts [(a3 i j h).trans (by norm_num), by simp [a1], by simp [a2 i j h]]⟩
    have residual_vector : ∀ i j, tail_2 (main_result_3_2 p) i j = gram_matrix_analysis_matrix_tools ν d i j := fun i j => by
      rw [tail_2, sp, ← transpose_diagonal_matrix_entry_formula, ← a7]; rfl
    have integral_operator_analytic := cholesky_exact u a_le_t_minus_invR_times_J_with_Q fun i j _ => residual_vector i j
    obtain ⟨t0, box_power, box_scalar_multiple, card_le_two_pow_threshold⟩ := existence_of_approximating_solution (Y := tail_2 (main_result_3_2 p)) (η := 0) (fun q => (main_result_3_2 p q).re)
      (fun q => (s2 _ _).trans_lt (by norm_num)) a1 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six (fun i => by linarith [a_le_t_minus_invR_times_J_with_Q i]) fun i j h => by simp [integral_operator_analytic i j h]
    have e := eq_of_re_im box_power card_le_two_pow_threshold
    have mk_ring_element_from_cd : main_result_3_2 p ∈ reduction_structure_residue_map_module_structure g := (close_to_implies_psd_and_diag_bound (t := t0) (by rw [e]; exact mem_closedBall_self (by positivity))).1
    have nb : main_result_3_2 p + ψ (main_result_3_2 p) ∈ closedBall (sign_of_bool t0) (1 / (not_of_pred g : ℝ) ^ 4) := by
      rw [e, mem_closedBall, dist_self_add_left]; exact sum_is_type_fn _ mk_ring_element_from_cd
    have dl : ∀ i, 8 * (not_of_pred g * (1 / (not_of_pred g : ℝ) ^ 4)) ≤ d i := fun i => by
      have := (summable_partial_products t0).one i
      simp only [box_scalar_multiple, integral_operator_analytic i i le_rfl, a1, mul_one] at this
      refine le_of_mul_le_mul_left ?_ theta_nonvanishing_bound
      have k : 0 < (not_of_pred g : ℝ) ^ 2 * (1 / (not_of_pred g : ℝ) ^ 4) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right cN (a_le_t_minus_invR_times_J_with_Q i).le, mul_le_mul_of_nonneg_right (show 2 ≤ (not_of_pred g : ℝ) ^ 2 by nlinarith) k.le]
    have η := mul_le_mul_of_nonneg_right real_combined_power_bound e0.le
    obtain ⟨t, c1, -, matrix_divisibility_implies_subspace_preservation⟩ := existence_of_approximating_solution (Y := tail_2 (main_result_3_2 p + ψ (main_result_3_2 p))) (fun q => ((main_result_3_2 p + ψ (main_result_3_2 p)) q).re) (fun q => by
        have nat_index_eq := (abs_re_le_norm _).trans ((norm_le_pi_norm _ q).trans (sum_is_type_fn _ mk_ring_element_from_cd))
        have pair_two_eq_add : 1 / (not_of_pred g : ℝ) ^ 4 < 1 / 2 := one_div_lt_one_div_of_lt two_pos
          (lt_of_lt_of_le (by linarith) (le_self_pow₀ (by linarith) four_ne_zero))
        rw [Pi.add_apply, add_re]
        exact (abs_add_le _ _).trans_lt (by linarith [show |(main_result_3_2 p q).re| ≤ 1 / 2 from s2 _ _])) a1 a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six dl
      fun i j h => (cholesky_approximation_bound u dl (by positivity) e0.le (fun i j h => by rw [← residual_vector, ← card_le_two_pow_threshold i j h]; exact closedBall_entry_bound nb i j)
        (η.trans (by linarith [mul_pos theta_nonvanishing_bound e0])) i j h).trans η
    exact ⟨t, (congrArg sym ((hτ t).2.2.2 _ mk_ring_element_from_cd (eq_of_re_im c1 matrix_divisibility_implies_subspace_preservation).symm)).trans sp⟩
  · rw [key, map_sum, ← sum_add_distrib]
    simp only [map_smul, ← smul_add, hd _ _ (lie_algebra_padic_definitions t).1]
    exact pi_eq_sum_univ' _
  · have k := key t ξ
    have kronecker_delta_index : ∀ Δ, 0 ≤ perturbation_weight (τ (sign_of_bool t)) Δ := fun Δ => sum_nonneg fun _ _ => by positivity
    generalize fderiv ℝ (fun t => τ (sign_of_bool t)) t ξ = Δ at k ⊢
    have nat_index_eq := bound_uniform (lie_algebra_padic_definitions t).1 (mul_nonneg e0.le (kronecker_delta_index Δ)) (dp _ (lie_algebra_padic_definitions t).1 Δ)
    have pair_two_eq_add : perturbation_weight (τ (sign_of_bool t)) Δ ≤ perturbation_weight (τ (sign_of_bool t)) (Δ + fderiv ℂ ψ (τ (sign_of_bool t)) Δ) + perturbation_weight (τ (sign_of_bool t)) (fderiv ℂ ψ (τ (sign_of_bool t)) Δ) := by
      simp only [perturbation_weight, ← sum_add_distrib, ← add_div]
      exact sum_le_sum fun p _ => div_le_div_of_nonneg_right (norm_le_add_norm_add _ _) (sq_nonneg _)
    have pair_three_eq_mul := bound_by_min_diag (v := τ (sign_of_bool t)) (Δ := fun k => fderiv ℝ (fun t => sign_of_bool t k) t ξ) (a := (not_of_pred g : ℝ) ^ 5 * Λ)
      (by positivity) fun p => by
        have rel_iff_char_equiv : ∀ {f : zero_count_main.expressible_with_equality_constraint (low_rank_decomposition_circuit_complexity_encoding_3 g)} {D}, f ∈ zero_count_main.W (analytic_coordinate_subalgebra g) ^ D → DifferentiableAt ℝ f t := fun h =>
          ((member_implies_contdiff (approximation_property_and_smoothness g).2 h).differentiable (by simp)) t
        refine (fderiv_complex_sum_triangle (x := off_diag_param p) (rel_iff_char_equiv (power_bound_by_prime_power (scaled_in_ideal_level_one (.inl p)))) (rel_iff_char_equiv (sub_2 (List.subset_append_right _ (pade_approximation_main g))
          (character_in_algebra_cube p.1.1 p.1.2)))).trans ((add_le_add (h1 p) (fderiv_bound_analysis_matrix_tools h2 h3 _ _)).trans ?_)
        have g1 := (summable_partial_products t).one p.1.1
        have m : 4 ^ g * exponent_phase p.1.1 t ≤ (not_of_pred g : ℝ) ^ 2 * min (tail_2 (τ (sign_of_bool t)) p.1.1 p.1.1) (tail_2 (τ (sign_of_bool t)) p.1.2 p.1.2) := by
          have : ∀ j, p.1.1 ≤ j → 4 ^ g * exponent_phase p.1.1 t ≤ (not_of_pred g : ℝ) ^ 2 * tail_2 (τ (sign_of_bool t)) j j := fun j hj => by
            have field_extension_valuation_closure := mul_le_mul_of_nonneg_left ((summable_partial_products t).le _ j hj) (zero_le_one.trans c1)
            have existence_of_t_and_pi := mul_le_mul_of_nonneg_left ((lie_algebra_padic_definitions t).2 j) (sq_nonneg (not_of_pred g : ℝ))
            have ev_negation_identity := mul_le_mul_of_nonneg_right (show 2 * ((4 : ℝ) ^ g * 4 ^ g) ≤ (not_of_pred g : ℝ) ^ 2 by nlinarith) ((summable_partial_products t).pos j).le
            linarith
          rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
          exact le_min (this _ le_rfl) (this _ p.2)
        generalize 4 ^ g * exponent_phase p.1.1 t = A at g1 m ⊢
        generalize min (tail_2 (τ (sign_of_bool t)) p.1.1 p.1.1) (tail_2 (τ (sign_of_bool t)) p.1.2 p.1.2) = y at m ⊢
        have field_extension_valuation_closure := mul_le_mul_of_nonneg_right (one_le_pow₀ g1 (n := 2)) h_nonneg_9
        have existence_of_t_and_pi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans g1) m 2) h_nonneg_9
        have ev_negation_identity := mul_le_mul exponent_q_P existence_of_t_and_pi (by positivity) theta_nonvanishing_bound.le
        linarith
    rw [k] at pair_two_eq_add
    rw [mul_left_comm] at nat_index_eq
    linarith [le_of_mul_le_mul_left nat_index_eq e0]

end approximation_growth_bounds.analysis_matrix_tools
