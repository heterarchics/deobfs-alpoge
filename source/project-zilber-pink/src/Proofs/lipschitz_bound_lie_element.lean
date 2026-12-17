import Proofs.approximation_data_main
import Proofs.monotone_in_bound
import Proofs.equiv_positive_definite
import Proofs.pp_radical_adjoint_eigenvalues

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.approximation_data_main.polynomial_analyticity
open Matrix almost_complex_lattice_automorphic analytic_diophantine_approximation Filter Metric group_action_analytic_solution.bilinear_symplectic_bounds

theorem nz (x : ℤ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem fiber_norm_scaling (x : ℝ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem ev {n : ℕ} (C : ℝ) (e : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ y : vec_2 n ℝ, C * (1 + ‖y‖) ^ e ≤ diophantine_approximation_and_covering.filter_add_step b y := by
  filter_upwards [eventually_ge_atTop (e + 1), fiber_norm_scaling C] with b l k y
  refine le_trans ?_ (diophantine_approximation_and_covering.tower_lower_bound_pow l)
  rw [mul_pow]
  exact mul_le_mul (k.trans (le_self_pow₀ (Nat.one_le_cast.2 (by omega)) e.succ_ne_zero))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) e.le_succ) (by positivity) (by positivity)
theorem rational_num_bound {T j y w : ℝ} (spec_condition_a : 0 ≤ T) (ring_int_embedding : 0 ≤ j) (y0_in_domain_X : 0 ≤ y) (w_is_grade_zero : 0 ≤ w) (h : w ≤ T * (j + y + w))
    (l : 2 * T * ((1 + j) * (1 + y)) ≤ 1) : w ≤ 1 := by
  have a := mul_nonneg spec_condition_a ring_int_embedding
  have b := mul_nonneg spec_condition_a y0_in_domain_X
  have c := mul_nonneg a y0_in_domain_X
  linarith [mul_le_mul_of_nonneg_right (show 2 * T ≤ 1 by linarith) w_is_grade_zero]

section
variable {n : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
include left_kernel_of_one_minus_eps
theorem inv_apply_2 : ∃ C : ℝ, 0 < C ∧ ∀ (b : vec_2 n ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 → (1 + ε) • b ∈ Lie.ramsey_countable_set_all L J →
    ∀ y, ε * ‖y‖ ≤ C * ‖y - ad L ℝ b *ᵥ y‖ := by
  obtain ⟨s, s0, hs⟩ := pos_def_lower_bound_bilinear_symplectic_bounds left_kernel_of_one_minus_eps.2
  obtain ⟨B, e_base_sequence, hB⟩ := bilinear_deriv_lift (fin_sum_inclusion L J)
  refine ⟨2 * B / s, by positivity, fun b ε e0 e1 h y => ?_⟩
  have i_two_ge_one := bilin_ad_decreasing left_kernel_of_one_minus_eps h y
  have inv_gamma_mul_eq_one : 0 ≤ fin_sum_inclusion L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (invariant_2 _ _).symm ▸ left_kernel_of_one_minus_eps.2.posSemidef.dotProduct_mulVec_nonneg _
  have iterate_three_eq_compose := (le_abs_self _).trans (hB y (y - ad L ℝ b *ᵥ y))
  have iterate_four_eq_compose : s * ‖y‖ ^ 2 ≤ fin_sum_inclusion L J y y := (invariant_2 y y).symm ▸ hs y
  simp only [group_action_analytic_solution.bilinear_symplectic_bounds.ad_smul_linear_bilinear_symplectic_bounds, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    bilin_symmetric left_kernel_of_one_minus_eps (ad L ℝ b *ᵥ y) y] at i_two_ge_one inv_gamma_mul_eq_one iterate_three_eq_compose
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * ‖y - ad L ℝ b *ᵥ y‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left iterate_three_eq_compose (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left iterate_four_eq_compose e0.le,
    mul_le_mul_of_nonneg_left e1 p]
theorem minimizer_stability : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.ramsey_countable_set_all L J, ∀ b' ∈ Lie.ramsey_countable_set_all L J, C * (1 + ‖Lie.epsilon_lift L J b‖) ^ 2 * ‖b' - b‖ ≤ 1 →
    ‖Lie.epsilon_lift L J b' - Lie.epsilon_lift L J b‖ ≤ 1 := by
  obtain ⟨a, a0, h⟩ := bounded_of_succ left_kernel_of_one_minus_eps almost_complex_lattice_automorphic.L.homogeneous_polynomial_extension_holds
  obtain ⟨C, C0, k⟩ := inv_apply_2 left_kernel_of_one_minus_eps
  obtain ⟨A, mem_A_zero_iff, hA⟩ := ad_bounded_bilinear_symplectic_bounds L
  obtain ⟨δ, d0, d1, derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ a := ⟨min 1 a, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨2 * (C * A * (1 + ‖J‖)) / δ, by positivity, fun b m b' m' l => ?_⟩
  have e := jac_times_prod m
  have e' := jac_times_prod m'
  have h := h b m
  generalize Lie.epsilon_lift L J b = y at *
  generalize Lie.epsilon_lift L J b' = y' at *
  have n0 := norm_nonneg y
  have k := k b (δ / (1 + ‖y‖)) (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (h _ (by positivity) (by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right derivation_of_cross_ratio_formula_derivation_elliptic_curve_identities n0])) (y' - y)
  have q : y' - y - ad L ℝ b *ᵥ (y' - y) = ad L ℝ (b' - b) *ᵥ (J + y + (y' - y)) := by
    rw [show ad L ℝ (b' - b) = ad L ℝ b' - ad L ℝ b from map_sub (automorphic_forms_lie_algebra.B.ad_linear_map_simultaneous_diagonalization_lie L ℝ) b' b]
    simp only [sub_mulVec, mulVec_add, mulVec_sub]
    linear_combination e' - e
  rw [q, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← le_div_iff₀' d0] at k
  refine rational_num_bound (T := C * A * ‖b' - b‖ * (1 + ‖y‖) / δ) (by positivity) (norm_nonneg J) n0 (norm_nonneg _) (k.trans ?_)
    (le_of_eq_of_le (by ring) l)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hA _ _).trans
    (mul_le_mul_of_nonneg_left norm_add₃_le (by positivity))) C0.le) (by positivity)) d0.le).trans_eq (by ring)
end

theorem reindex_family_via_equiv_structure_transfer_via_reindexing {D : data_bundle_almost_complex_lattice_automorphic} (c : group_action_analytic_solution.chart_data_structure D) : ∀ᶠ b : ℕ in atTop, ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧
    ∀ v ∈ closedBall (c.cd y) (nat_poly_bound_growth_bound_predicates b ‖y‖)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ 1 := by
  obtain ⟨δ, d0, -, hδ⟩ := max_distance c L.lie_algebra_property_instance L.lie_instance L.homogeneous_polynomial_extension_holds
  obtain ⟨C, C0, hC⟩ := minimizer_stability D.mem
  obtain ⟨R, hR⟩ := c.op.2.2.1.exists_norm_le
  obtain ⟨E, -, hE⟩ := (LinearMap.toContinuousLinearMap (group_action_analytic_solution.polynomial_data_structure.re_part_linear_map D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ)).bound
  filter_upwards [ev (n := D.n) (2 / δ) 1, ev (n := D.n) (C * E) 2, fiber_norm_scaling R] with b h1 h2 h3 y m
  obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 y m
  refine ⟨(hR _ m1).trans h3, fun v k => ?_⟩
  have r : diophantine_approximation_and_covering.filter_add_step b y * ‖v - c.cd y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 k) diophantine_approximation_and_covering.tower_positive_diophantine_approximation_and_covering.le).trans_eq (mul_inv_cancel₀ diophantine_approximation_and_covering.tower_positive_diophantine_approximation_and_covering.ne')
  have o : v ∈ c.Ω := hδ _ m1 (by
    have := (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)).trans r
    rw [pow_one, mul_assoc, div_mul_eq_mul_div, div_le_one d0] at this
    rw [mem_ball_iff_norm, double_poly_map, lt_div_iff₀ (by positivity)]
    linarith)
  have u := alternating_bilinear_form_siegel_parabolic_covering c L.lie_algebra_property_instance L.lie_instance m1
  have u' := alternating_bilinear_form_siegel_parabolic_covering c L.lie_algebra_property_instance L.lie_instance o
  have := hC _ u.1 _ u'.1
  rw [← u.2, ← u'.2, double_poly_map, ← map_sub, ← mulVec_sub] at this
  exact ⟨o, this ((mul_le_mul_of_nonneg_left (hE (v - c.cd y)) (by positivity)).trans (le_of_eq_of_le (by ring)
    ((mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _)).trans r)))⟩
theorem quadratic_form_real_part_nonnegativity {D : data_bundle_almost_complex_lattice_automorphic} {y : vec_2 D.n ℝ} (h : y ∈ D.X) (e : vec_2 D.n ℂ) : 0 ≤ prime_power_vanishing D y e :=
  have q : ∀ x, 0 ≤ x ⬝ᵥ D.real_quadratic_operator y *ᵥ x := (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.scaled_y0 h).2.posSemidef.dotProduct_mulVec_nonneg
  (add_nonneg (q fun i => (e i).re) (q fun i => (e i).im)).trans_eq (by
    simp [prime_power_vanishing, dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib])

theorem opaque_structural_consequence (c2 : galois_descent_framework.structure_nonempty_galois_descent_framework) (tr : transfer_principle_theta_series_lie_algebra) (product_height : idempotent_exists) : eventually_good_tower_exists := fun D => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨c, h⟩ := group_action_analytic_chart_data.rho_structure.analytic_equivalence_bound_exists D
  obtain ⟨e, Ψ, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := product_height D
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 65536, eventually_ge_atTop D.n, eventually_ge_atTop c, fiber_norm_scaling ‖D.y₀‖, reindex_family_via_equiv_structure_transfer_via_reindexing K.tochart_data_structure,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => nz |D.L.c i j k|,
    eventually_all.2 fun i => eventually_all.2 fun p => (fiber_norm_scaling ‖K.A p i‖).and (fiber_norm_scaling ‖K.B i p‖),
    eventually_all.2 fun i => eventually_all.2 fun j => (fiber_norm_scaling ‖e i j‖).and (fiber_norm_scaling ‖Ψ i j‖)] with b l1 choice_q_H_pi_bound m_divisible_by_three choice_cp_log_q_bound le_H_plus_one_times_pi choice_H_plus_one_le_2_b choice_b_le_T not_dvd_eight
  refine ⟨⟨⟨l1, choice_q_H_pi_bound, choice_H_plus_one_le_2_b⟩, fun β z ρ m a t u => group_action_analytic_chart_data.rho_structure.equiv_monotone_scale (m (mem_ball_self (pos_of_mem_ball u))) (m u) (pow_le_pow_right₀
    ((one_le_div (sub_pos.2 (mem_ball_iff_norm.1 u))).2 (sub_le_self _ (norm_nonneg _))) m_divisible_by_three) (h β z ρ m a t u), fun y m y₁ m₁ v =>
      (tr D y m y₁ m₁ v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l1) (quadratic_form_real_part_nonnegativity m _))⟩, ⟨choice_cp_log_q_bound, choice_b_le_T⟩, le_H_plus_one_times_pi, e, Ψ, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top, not_dvd_eight⟩

end fast_growing_bounds_algebraic.approximation_data_main.polynomial_analyticity
