import Proofs.implication_chain_framework

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.main_implication_framework

open main_multivariable_approximation (second_derivative_axioms cauchy_integral_torus bochner_inequality_with_compensation cauchy_riemann_approximation)

namespace base_implies_chain_c_holds

open Set Filter Topology Metric
open scoped ContDiff ComplexConjugate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation complex_hessian_quadratic_form_main_multivariable_approximation)

theorem frame_scalar_matrix_proportionality {M c ε u K : ℝ} (hM : 0 < M) (hc : 0 < c) (hε : 0 < ε) (hu0 : 0 ≤ u)
    (hK : M ^ 3 / (c * ε ^ 2) ≤ K) : M * u ≤ c * K * u ^ 3 + ε := by
  have hK' : M ^ 3 / ε ^ 2 ≤ c * K := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hK
    nlinarith
  have hu3 : 0 ≤ u ^ 3 := by positivity
  by_cases h : M * u ≤ ε
  · have : 0 ≤ c * K * u ^ 3 := le_trans (mul_nonneg (by positivity) hu3)
      (mul_le_mul_of_nonneg_right hK' hu3)
    linarith
  · replace h := not_le.mp h
    have h2 : ε ^ 2 ≤ (M * u) ^ 2 := by nlinarith
    have h3 : M * u ≤ M ^ 3 / ε ^ 2 * u ^ 3 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : M * u * ε ^ 2 ≤ M * u * (M * u) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      nlinarith [this]
    have h4 : M ^ 3 / ε ^ 2 * u ^ 3 ≤ c * K * u ^ 3 := mul_le_mul_of_nonneg_right hK' hu3
    linarith

theorem cubic_product_third_derivative_bound (full_closure_structure_instance : full_closure_properties_bundle) {n : ℕ} (θ τ : complex_vector_main_multivariable_approximation n → ℝ) (y v : complex_vector_main_multivariable_approximation n) (P : ℝ)
    (hθ : ContDiffAt ℝ 2 θ y) (hτ : ContDiffAt ℝ 2 τ y) (h_siegel_exists : 0 ≤ θ y) (h_theta_le_bound : θ y ≤ 1)
    (hP : 1 ≤ P) (g_nonzero_tau : 0 ≤ τ y) (aeval_residual_eq : τ y ≤ P)
    (h_fderiv_bound : ‖fderiv ℝ θ y‖ ≤ P) (h_fderiv2_bound_2 : ‖fderiv ℝ (fderiv ℝ θ) y‖ ≤ P)
    (fderiv_bound : ‖fderiv ℝ τ y‖ ≤ P) (h_fderiv2_bound : ‖fderiv ℝ (fderiv ℝ τ) y‖ ≤ P) :
    complex_hessian_quadratic_form_main_multivariable_approximation (fun z => θ z ^ 3 * τ z) y v ≤ 16 * P ^ 3 * θ y * squared_norm_sum_main_multivariable_approximation v := by
  have hχ : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 3) (θ y) :=
    (by fun_prop : ContDiff ℝ 2 (fun t : ℝ => t ^ 3)).contDiffAt
  have moller_column_decomposition : deriv (fun t : ℝ => t ^ 3) = fun t => 3 * t ^ 2 := by
    funext t; simp
  have modular_difference_expression_derivative : deriv (deriv (fun t : ℝ => t ^ 3)) (θ y) = 6 * θ y := by
    rw [moller_column_decomposition]; simp; ring
  have h_last_8 : ContDiffAt ℝ 2 (fun z => θ z ^ 3) y := hθ.pow 3
  have H_product_rule := (full_closure_structure_instance.second.cont_diff_product n (fun z => θ z ^ 3) τ 0 y v h_last_8 hτ).2.2.2.2
  have h_poly_ineq : complex_hessian_quadratic_form_main_multivariable_approximation (fun z => θ z ^ 3) y v =
      3 * θ y ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation θ y v + 6 * θ y * ‖complex_derivative_of_real θ y v‖ ^ 2 := by
    have := full_closure_structure_instance.complex_hessian_quadratic_form_main_multivariable_approximation.2.2.1 (complex_vector_main_multivariable_approximation n) (fun t : ℝ => t ^ 3) θ y v hθ hχ
    rw [modular_difference_expression_derivative, moller_column_decomposition] at this
    exact this
  have hr : complex_derivative_of_real (fun z => θ z ^ 3) y v = ((3 * θ y ^ 2 : ℝ) : ℂ) * complex_derivative_of_real θ y v := by
    have := full_closure_structure_instance.first.real n (fun t : ℝ => t ^ 3) θ y v (hθ.differentiableAt (by simp))
      (hχ.differentiableAt (by simp))
    rw [moller_column_decomposition] at this
    exact this
  rw [h_poly_ineq, hr] at H_product_rule
  rw [H_product_rule]
  have h_closure_2 := (full_closure_structure_instance.second.deriv_prop n θ θ y v).1
  have h_first_proj := (full_closure_structure_instance.second.deriv_prop n τ τ y v).1
  have h_bound_90 := (full_closure_structure_instance.first.bound n θ y v v).1
  have closure_bound := (full_closure_structure_instance.first.bound n τ y v v).1
  have hN := (full_closure_structure_instance.first.bound n θ y v v).2.2.1
  have hasFDeriv_re_of_hasDerivAt : (((3 * θ y ^ 2 : ℝ) : ℂ) * complex_derivative_of_real θ y v * conj (complex_derivative_of_real τ y v)).re ≤
      3 * θ y ^ 2 * (‖complex_derivative_of_real θ y v‖ * ‖complex_derivative_of_real τ y v‖) := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    ring
  set a := θ y
  set T := τ y
  set s := ‖v‖
  set X := ‖complex_derivative_of_real θ y v‖
  set Y := ‖complex_derivative_of_real τ y v‖
  have hs : 0 ≤ s := norm_nonneg _
  have h_log_height_nonneg_3 : 0 ≤ X := norm_nonneg _
  have log_height_nonneg_5 : 0 ≤ Y := norm_nonneg _
  clear_value a T s X Y
  have hP0 : 0 ≤ P := by linarith
  have norm_map_le_x : X ≤ P * s := h_bound_90.trans (mul_le_mul_of_nonneg_right h_fderiv_bound hs)
  have evals_vanish : Y ≤ P * s := closure_bound.trans (mul_le_mul_of_nonneg_right fderiv_bound hs)
  have h_hessian_bound : |complex_hessian_quadratic_form_main_multivariable_approximation θ y v| ≤ P * s ^ 2 := h_closure_2.trans (mul_le_mul_of_nonneg_right h_fderiv2_bound_2 (by positivity))
  have hessian_bound : |complex_hessian_quadratic_form_main_multivariable_approximation τ y v| ≤ P * s ^ 2 := h_first_proj.trans (mul_le_mul_of_nonneg_right h_fderiv2_bound (by positivity))
  have analytic_equiv_property_implication : a ^ 3 ≤ a := by nlinarith [mul_nonneg h_siegel_exists h_siegel_exists]
  have main_implication_one_holds_number_theoretic_transfer : a ^ 2 ≤ a := by nlinarith
  have hPs : 0 ≤ P * s ^ 2 := by positivity
  have t1 : a ^ 3 * complex_hessian_quadratic_form_main_multivariable_approximation τ y v ≤ a * (P * s ^ 2) :=
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hessian_bound) (by positivity)).trans
      (mul_le_mul_of_nonneg_right analytic_equiv_property_implication hPs)
  have h_le_smul_symm : complex_hessian_quadratic_form_main_multivariable_approximation θ y v * T ≤ P * s ^ 2 * P :=
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h_hessian_bound) g_nonzero_tau).trans
      (mul_le_mul_of_nonneg_left aeval_residual_eq hPs)
  have t2 : 3 * a ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation θ y v * T ≤ a * (3 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left h_le_smul_symm (by positivity : (0 : ℝ) ≤ 3 * a ^ 2)
    have h' : 3 * a ^ 2 * (P * s ^ 2 * P) ≤ 3 * a * (P * s ^ 2 * P) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 3 * a ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation θ y v * T = 3 * a ^ 2 * (complex_hessian_quadratic_form_main_multivariable_approximation θ y v * T) := by ring
      _ ≤ 3 * a ^ 2 * (P * s ^ 2 * P) := h
      _ ≤ 3 * a * (P * s ^ 2 * P) := h'
      _ = a * (3 * P ^ 2 * s ^ 2) := by ring
  have hX2 : X ^ 2 ≤ (P * s) ^ 2 := pow_le_pow_left₀ h_log_height_nonneg_3 norm_map_le_x 2
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : 6 * a * X ^ 2 * T ≤ a * (6 * P ^ 3 * s ^ 2) := by
    have h := mul_le_mul hX2 aeval_residual_eq g_nonzero_tau (by positivity)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 6 * a)
    calc 6 * a * X ^ 2 * T = 6 * a * (X ^ 2 * T) := by ring
      _ ≤ 6 * a * ((P * s) ^ 2 * P) := h'
      _ = a * (6 * P ^ 3 * s ^ 2) := by ring
  have hXY : X * Y ≤ (P * s) * (P * s) := mul_le_mul norm_map_le_x evals_vanish log_height_nonneg_5 (by positivity)
  have symplectic_action_implies_matrix_en : 2 * (3 * a ^ 2 * (X * Y)) ≤ a * (6 * P ^ 2 * s ^ 2) := by
    have h := mul_le_mul_of_nonneg_left hXY (by positivity : (0 : ℝ) ≤ 6 * a ^ 2)
    have h' : 6 * a ^ 2 * ((P * s) * (P * s)) ≤ 6 * a * ((P * s) * (P * s)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc 2 * (3 * a ^ 2 * (X * Y)) = 6 * a ^ 2 * (X * Y) := by ring
      _ ≤ 6 * a ^ 2 * ((P * s) * (P * s)) := h
      _ ≤ 6 * a * ((P * s) * (P * s)) := h'
      _ = a * (6 * P ^ 2 * s ^ 2) := by ring
  have hsum : a ^ 3 * complex_hessian_quadratic_form_main_multivariable_approximation τ y v + (3 * a ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * complex_derivative_of_real θ y v * conj (complex_derivative_of_real τ y v)).re ≤
      a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) := by
    have exp_nilpotent_intertiner : a ^ 3 * complex_hessian_quadratic_form_main_multivariable_approximation τ y v + (3 * a ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation θ y v + 6 * a * X ^ 2) * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * complex_derivative_of_real θ y v * conj (complex_derivative_of_real τ y v)).re =
        a ^ 3 * complex_hessian_quadratic_form_main_multivariable_approximation τ y v + 3 * a ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation θ y v * T + 6 * a * X ^ 2 * T +
        2 * (((3 * a ^ 2 : ℝ) : ℂ) * complex_derivative_of_real θ y v * conj (complex_derivative_of_real τ y v)).re := by ring
    have h_exp_bound_3 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) = a * (P * s ^ 2) +
        a * (3 * P ^ 2 * s ^ 2) + a * (6 * P ^ 3 * s ^ 2) + a * (6 * P ^ 2 * s ^ 2) := by ring
    rw [exp_nilpotent_intertiner, h_exp_bound_3]
    linarith [t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, hasFDeriv_re_of_hasDerivAt]
  have hP2 : P ^ 2 ≤ P ^ 3 := by nlinarith
  have hP1 : P ≤ P ^ 3 := by nlinarith
  have hfin : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ 16 * P ^ 3 * a * squared_norm_sum_main_multivariable_approximation v := by
    have h1 : P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2 ≤ 16 * P ^ 3 := by linarith
    have h2 : a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : a * s ^ 2 * (16 * P ^ 3) ≤ a * squared_norm_sum_main_multivariable_approximation v * (16 * P ^ 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN h_siegel_exists) (by positivity)
    calc a * s ^ 2 * (P + 3 * P ^ 2 + 6 * P ^ 3 + 6 * P ^ 2) ≤ a * s ^ 2 * (16 * P ^ 3) := h2
      _ ≤ a * squared_norm_sum_main_multivariable_approximation v * (16 * P ^ 3) := h3
      _ = 16 * P ^ 3 * a * squared_norm_sum_main_multivariable_approximation v := by ring
  have : a ^ 3 * complex_hessian_quadratic_form_main_multivariable_approximation τ y v + (3 * a ^ 2 * complex_hessian_quadratic_form_main_multivariable_approximation θ y v + 6 * a * X ^ 2) * T +
      2 * (((3 * a ^ 2 : ℝ) : ℂ) * complex_derivative_of_real θ y v * conj (complex_derivative_of_real τ y v)).re ≤ 16 * P ^ 3 * a * squared_norm_sum_main_multivariable_approximation v :=
    hsum.trans hfin
  exact this

theorem rank_bound_induction : base_implies_chain_c := by
  intro full_closure_structure_instance smoothed_step_function n B Q τ hB hQ q_diagonal_mul_b hτ hpos
  obtain ⟨G, kappa_witness, hG, term_khvlaq, h_continuous_on_6, h_extra_12, hκs, smooth_fn_bound, h_constants, h_smoothed⟩ := smoothed_step_function n B Q hB hQ q_diagonal_mul_b
  have h_ball_open : IsOpen B := hB.1
  obtain ⟨δ, hδ, h_coefficient⟩ := h_continuous_on_6.exists_cthickening_subset_open h_ball_open h_extra_12
  obtain ⟨θ, hθs, h_theta_eq, h_support_eq_one, h_theta_le_bound⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (Metric.isOpen_thickening (δ := δ / 2) (E := closure G)) isClosed_closure
    (Metric.self_subset_thickening (half_pos hδ) _)
  set W := Metric.thickening δ (closure G) with h_span_2
  have h_tsupport_subset_3 : tsupport θ ⊆ W := by
    rw [tsupport, h_support_eq_one]
    exact (Metric.closure_thickening_subset_cthickening _ _).trans
      (Metric.cthickening_subset_thickening' hδ (by linarith) _)
  have w_continuous_on : IsCompact (closure W) :=
    (h_continuous_on_6.cthickening (r := δ)).of_isClosed_subset isClosed_closure
      (Metric.closure_thickening_subset_cthickening _ _)
  have coeff_sum_bounded : closure W ⊆ B := (Metric.closure_thickening_subset_cthickening _ _).trans h_coefficient
  have h_subset_closure : W ⊆ B := subset_closure.trans coeff_sum_bounded
  have h_dim_bound_4 : G ⊆ W := subset_closure.trans (Metric.self_subset_thickening hδ _)
  have h_theta_bounds_2 : ∀ y, 0 ≤ θ y ∧ θ y ≤ 1 := fun y => h_theta_eq ⟨y, rfl⟩
  have h_theta_zero_outside : ∀ y, y ∉ B → θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (h_subset_closure (h_tsupport_subset_3 h)))
  set τ' : complex_vector_main_multivariable_approximation n → ℝ := fun z => θ z ^ 3 * τ z with def_tau_prime
  have h_tsupport_subset : tsupport τ' ⊆ W := by
    refine (tsupport_mul_subset_left).trans (Set.Subset.trans ?_ h_tsupport_subset_3)
    refine closure_mono fun x hx => ?_
    rw [Function.mem_support] at hx ⊢
    intro h0
    apply hx
    simp [h0]
  have h_cont_diff_smooth : ContDiff ℝ ∞ τ' := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ B
    · exact (hθs.contDiffAt.pow 3).mul (hτ.contDiffAt (h_ball_open.mem_nhds hy))
    · have hy' : y ∉ tsupport τ' := fun h => hy (h_subset_closure (h_tsupport_subset h))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hy')
  have h_tau_nonneg : ∀ y, 0 ≤ τ' y := by
    intro y
    by_cases hy : y ∈ B
    · exact mul_nonneg (pow_nonneg (h_theta_bounds_2 y).1 3) (hpos y hy).le
    · simp [τ', h_theta_zero_outside y hy]
  have h_smooth_bump : smooth_bump_function W τ' :=
    ⟨h_cont_diff_smooth, w_continuous_on.of_isClosed_subset (isClosed_tsupport _) (h_tsupport_subset.trans subset_closure),
      h_tsupport_subset, h_tau_nonneg⟩
  have q_exists : EqOn τ' τ G := by
    intro y hy
    have : θ y = 1 := (h_theta_le_bound y).mp (subset_closure hy)
    simp [τ', this]
  have h_preimage_top : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have h_preimage_top_2 : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by simp
  obtain ⟨C1, spectrum_map_comp_2⟩ := w_continuous_on.exists_bound_of_continuousOn
    ((hτ.continuousOn_fderiv_of_isOpen h_ball_open h_preimage_top).mono coeff_sum_bounded)
  obtain ⟨galois_ring_of_integers, implication_chain_2⟩ := w_continuous_on.exists_bound_of_continuousOn
    (((hτ.fderiv_of_isOpen h_ball_open h_preimage_top_2).continuousOn_fderiv_of_isOpen h_ball_open le_rfl).mono coeff_sum_bounded)
  obtain ⟨ring_hom_commutes, valuation_bound_4⟩ := w_continuous_on.exists_bound_of_continuousOn (hτ.continuousOn.mono coeff_sum_bounded)
  obtain ⟨small_height_null_vector, nonarch_absval_prop⟩ := w_continuous_on.exists_bound_of_continuousOn
    (hθs.continuous_fderiv (by simp)).continuousOn
  obtain ⟨pigeonhole_height_bound_height_comparison_framework, denom_clearing⟩ := w_continuous_on.exists_bound_of_continuousOn
    ((hθs.fderiv_right h_preimage_top_2).continuous_fderiv (by simp)).continuousOn
  obtain ⟨existence_of_good_step, zeta_derivation⟩ := w_continuous_on.exists_bound_of_continuousOn
    ((hτ.continuousOn.mono coeff_sum_bounded).inv₀ fun y hy => (hpos y (coeff_sum_bounded hy)).ne')
  set P : ℝ := |C1| + |galois_ring_of_integers| + |ring_hom_commutes| + |small_height_null_vector| + |pigeonhole_height_bound_height_comparison_framework| + 1 with h_p_def_3
  have hPs := abs_nonneg C1; have := abs_nonneg galois_ring_of_integers; have := abs_nonneg ring_hom_commutes
  have := abs_nonneg small_height_null_vector; have := abs_nonneg pigeonhole_height_bound_height_comparison_framework
  have hP1 : 1 ≤ P := by linarith
  clear_value P
  set D : ℝ := |existence_of_good_step| + 1 with hd_def
  have hD : 0 < D := by positivity
  clear_value D
  have h_scaling_factor : ∀ y ∈ closure W, D⁻¹ ≤ τ y := by
    intro y hy
    have reduction_coordinate_height_dichotomy := zeta_derivation y hy
    have h_bound_76 := hpos y (coeff_sum_bounded hy)
    rw [Pi.inv_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h_bound_76)] at reduction_coordinate_height_dichotomy
    exact (inv_le_comm₀ h_bound_76 hD).mp (reduction_coordinate_height_dichotomy.trans (by linarith [le_abs_self existence_of_good_step]))
  refine ⟨G, W, τ', hG, Metric.isOpen_thickening, term_khvlaq, h_dim_bound_4, w_continuous_on, coeff_sum_bounded, h_smooth_bump, q_exists, ?_⟩
  intro ε hε
  set M : ℝ := 16 * P ^ 3 with matrix_def_proof
  have hM : 0 < M := by positivity
  clear_value M
  set K : ℝ := M ^ 3 / (D⁻¹ * ε ^ 2) + |Real.log ε| with h_k_def_2
  have hK0 : 0 ≤ K := by positivity
  have h_log_bound_34 : |Real.log ε| ≤ K := by
    have : 0 ≤ M ^ 3 / (D⁻¹ * ε ^ 2) := by positivity
    linarith
  have hKM : M ^ 3 / (D⁻¹ * ε ^ 2) ≤ K := by
    have := abs_nonneg (Real.log ε)
    linarith
  clear_value K
  have h_cont_diff_at_3 : ∀ y ∈ B, ContDiffAt ℝ 2 kappa_witness y := fun y hy =>
    (hκs.contDiffAt (h_ball_open.mem_nhds hy)).of_le (by simp)
  have h_hessian_linear : ∀ y ∈ B, ∀ v, complex_hessian_quadratic_form_main_multivariable_approximation (fun z => K * kappa_witness z) y v = K * complex_hessian_quadratic_form_main_multivariable_approximation kappa_witness y v := fun y hy v =>
    (full_closure_structure_instance.second.cont_diff_product n kappa_witness kappa_witness K y v (h_cont_diff_at_3 y hy) (h_cont_diff_at_3 y hy)).2.2.1
  refine ⟨fun z => K * kappa_witness z, contDiffOn_const.mul hκs, fun y hy => by simp [smooth_fn_bound y hy],
    fun y hy => ⟨mul_nonneg hK0 (h_constants y hy).1, fun v => ?_⟩, fun y hy => ⟨?_, fun v => ?_⟩⟩
  · rw [h_hessian_linear y hy v]; exact mul_nonneg hK0 ((h_constants y hy).2 v)
  · have h_choose_4 : y ∈ B \ G := ⟨h_subset_closure hy.1, hy.2⟩
    have h1 := (h_smoothed y h_choose_4).1
    have : -(K * kappa_witness y) ≤ Real.log ε := by
      have : K * 1 ≤ K * kappa_witness y := mul_le_mul_of_nonneg_left h1 hK0
      have : -|Real.log ε| ≤ Real.log ε := neg_abs_le _
      linarith
    calc Real.exp (-(K * kappa_witness y)) ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr this
      _ = ε := Real.exp_log hε
  · have h_choose_4 : y ∈ B := h_subset_closure hy.1
    have hy_witness : y ∈ closure W := subset_closure hy.1
    have h_continuous_theta : ContDiffAt ℝ 2 θ y := hθs.contDiffAt.of_le (by simp)
    have h_cont_diff_2 : ContDiffAt ℝ 2 τ y :=
      (hτ.contDiffAt (h_ball_open.mem_nhds h_choose_4)).of_le (by simp)
    have hT := valuation_bound_4 y hy_witness
    rw [Real.norm_eq_abs] at hT
    have hbound := cubic_product_third_derivative_bound full_closure_structure_instance θ τ y v P h_continuous_theta h_cont_diff_2 (h_theta_bounds_2 y).1 (h_theta_bounds_2 y).2 hP1
      (hpos y h_choose_4).le (by linarith [le_abs_self (τ y), le_abs_self ring_hom_commutes])
      (by linarith [nonarch_absval_prop y hy_witness, le_abs_self small_height_null_vector]) (by linarith [denom_clearing y hy_witness, le_abs_self pigeonhole_height_bound_height_comparison_framework])
      (by linarith [spectrum_map_comp_2 y hy_witness, le_abs_self C1]) (by linarith [implication_chain_2 y hy_witness, le_abs_self galois_ring_of_integers])
    have hN : 0 ≤ squared_norm_sum_main_multivariable_approximation v := le_trans (sq_nonneg _) (full_closure_structure_instance.first.bound n θ y v v).2.2.1
    have eval2_homogeneous_scaling_compatible_embedding_lifting := frame_scalar_matrix_proportionality (u := θ y) (K := K) hM (inv_pos.mpr hD) hε (h_theta_bounds_2 y).1
      hKM
    have hlv := (h_smoothed y ⟨h_choose_4, hy.2⟩).2 v
    rw [h_hessian_linear y h_choose_4 v]
    have e1 : D⁻¹ * K * θ y ^ 3 * squared_norm_sum_main_multivariable_approximation v ≤ τ' y * (K * complex_hessian_quadratic_form_main_multivariable_approximation kappa_witness y v) := by
      have h := mul_le_mul (h_scaling_factor y hy_witness) hlv hN (hpos y h_choose_4).le
      have h' := mul_le_mul_of_nonneg_left h (mul_nonneg hK0 (pow_nonneg (h_theta_bounds_2 y).1 3))
      simp only [τ']
      nlinarith [h']
    have e2 := mul_le_mul_of_nonneg_right eval2_homogeneous_scaling_compatible_embedding_lifting hN
    have : complex_hessian_quadratic_form_main_multivariable_approximation τ' y v ≤ M * θ y * squared_norm_sum_main_multivariable_approximation v := by
      simpa [matrix_def_proof] using hbound
    nlinarith [e1, e2, this]

end base_implies_chain_c_holds

theorem base_implies_chain_c_holds : base_implies_chain_c := base_implies_chain_c_holds.rank_bound_induction

end bounded_height_framework.height_bound_conjectures_2.main_implication_framework
