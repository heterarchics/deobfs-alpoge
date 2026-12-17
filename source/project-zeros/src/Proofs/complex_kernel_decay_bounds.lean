module

public import Proofs.dirichlet_series_error_kernel
public import Proofs.finite_difference_kernel
public import Proofs.log_derivative_integral_bound
public import Proofs.contour_integral_shift
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace spectral_character_approximation.complex_kernel_decay_bounds

open Complex MeasureTheory
open Filter Topology

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

noncomputable def auxiliary_complex_function_complex_kernel_decay_bounds (D : analytic_input_data sh) (σ : G) (ξ h : ℝ) (s : ℂ) : ℂ :=
  -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * finite_difference_integral_kernel ξ h s +
    dslope (fun z => finite_difference_integral_kernel ξ h z - finite_difference_integral_kernel ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)

theorem log_abs_bound_by_sqrt (y : ℝ) : Real.log (2 + |y|) ≤ 4 * √(1 + |y|) := by
  have hy0 := abs_nonneg y
  have e : (2 : ℝ) + |y| = 1 + (1 + |y|) := by ring
  rw [e]
  have h1 := Real.log_sqrt (show (0 : ℝ) ≤ 1 + (1 + |y|) by positivity)
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + (1 + |y|) by positivity))
  have h3 : √(1 + (1 + |y|)) ≤ 2 * √(1 + |y|) :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
  linarith

theorem kernel_norm_bound_complex_kernel_decay_bounds {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (h0 : 3 / 5 ≤ s.re)
    (h1 : s.re ≤ 2) :
    ‖finite_difference_integral_kernel ξ h s‖ ≤ 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
  have hy0 := abs_nonneg s.im
  have h_nonvanishing_8 := hh.ne'
  have hsn : 3 / 10 * (1 + |s.im|) ≤ ‖s‖ := by
    have a1 := Complex.re_le_norm s
    have a2 := Complex.abs_im_le_norm s
    linarith
  have h_one_le_s : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
    have a1 := Complex.re_le_norm (s + 1)
    have a2 := Complex.abs_im_le_norm (s + 1)
    rw [Complex.add_re, Complex.one_re] at a1
    rw [Complex.add_im, Complex.one_im, add_zero] at a2
    linarith
  have hb := kernel_norm_bound_spectral_character_approximation hξ hh (s := s) (by linarith)
  have omega1_relation : 0 ≤ (1 + ξ + h) ^ (3 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hP : (ξ + h) ^ (s.re + 1) ≤ (1 + ξ + h) ^ (3 : ℝ) :=
    le_trans (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith))
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have H_product_rule : 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) ≤ ‖s‖ * ‖s + 1‖ :=
    mul_le_mul hsn h_one_le_s (by positivity) (norm_nonneg _)
  have hden : h * (3 / 20 * (1 + |s.im|) ^ 2) ≤ h * ‖s‖ * ‖s + 1‖ := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    have e : 3 / 20 * (1 + |s.im|) ^ 2 = 3 / 10 * (1 + |s.im|) * ((1 + |s.im|) / 2) := by ring
    rw [e]
    exact H_product_rule
  have h_denom_witness : 0 < h * (3 / 20 * (1 + |s.im|) ^ 2) := mul_pos hh (by positivity)
  calc ‖finite_difference_integral_kernel ξ h s‖ ≤ 2 * (ξ + h) ^ (s.re + 1) / (h * ‖s‖ * ‖s + 1‖) := hb
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * ‖s‖ * ‖s + 1‖) :=
        div_le_div_of_nonneg_right (by linarith) (mul_nonneg (mul_nonneg hh.le (norm_nonneg _)) (norm_nonneg _))
    _ ≤ 2 * (1 + ξ + h) ^ (3 : ℝ) / (h * (3 / 20 * (1 + |s.im|) ^ 2)) :=
        div_le_div_of_nonneg_left (by linarith) h_denom_witness hden
    _ = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) / (1 + |s.im|) ^ 2 := by
        field_simp <;> ring

theorem slope_function_differentiable {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    DifferentiableOn ℂ (dslope (fun z => finite_difference_integral_kernel ξ h z - finite_difference_integral_kernel ξ h 1 * (2 / (z + 1))) 1)
      {z : ℂ | 0 < z.re} := by
  have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  refine (Complex.differentiableOn_dslope
    (hU.mem_nhds (by show (0 : ℝ) < (1 : ℂ).re; norm_num))).2 ?_
  intro z hz
  have hz' : 0 < z.re := hz
  have coordinate_satisfies_H : z + 1 ≠ 0 := by
    intro e
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have h1 : DifferentiableAt ℂ (finite_difference_integral_kernel ξ h) z := kernel_differentiable hξ hh hz'
  have h2 : DifferentiableAt ℂ (fun z : ℂ => finite_difference_integral_kernel ξ h 1 * (2 / (z + 1))) z := by
    fun_prop (disch := exact coordinate_satisfies_H)
  exact (h1.sub h2).differentiableWithinAt

theorem slope_norm_bound_exists {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) : ∃ bool_prod_fin_succ2 : ℝ, 0 ≤ bool_prod_fin_succ2 ∧
    ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖dslope (fun z => finite_difference_integral_kernel ξ h z - finite_difference_integral_kernel ξ h 1 * (2 / (z + 1))) 1 s‖ ≤
        bool_prod_fin_succ2 / (1 + |s.im|) ^ 2 := by
  have hd := slope_function_differentiable hξ hh
  have approximation_bound_8 : (Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    rw [Complex.mem_reProdIm] at hz
    show 0 < z.re
    linarith [hz.1.1]
  obtain ⟨height_bound_exponent_core_height_inequality, combined_geometry_hyp⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_bound_of_continuousOn
    (hd.continuousOn.mono approximation_bound_8)
  obtain ⟨coproduct_type, h_bound_product⟩ : ∃ coproduct_type : ℝ, coproduct_type = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  have hensel_lift_nonneg : 0 ≤ coproduct_type := by
    rw [h_bound_product]
    exact div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _)) (by linarith)
  obtain ⟨t1, height_eq_one_when_in_ring⟩ : ∃ t1 : ℝ, t1 = ‖finite_difference_integral_kernel ξ h 1‖ := ⟨_, rfl⟩
  have ten_le_t : 0 ≤ t1 := by rw [height_eq_one_when_in_ring]; exact norm_nonneg _
  have h_height_nonneg := abs_nonneg height_bound_exponent_core_height_inequality
  refine ⟨9 * |height_bound_exponent_core_height_inequality| + 3 / 2 * (coproduct_type + 4 * t1), by positivity, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  by_cases hy2 : |s.im| ≤ 2
  · have hmem : s ∈ Set.Icc (3 / 5 : ℝ) 2 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      rw [Complex.mem_reProdIm]
      exact ⟨⟨h0, h1⟩, abs_le.1 hy2⟩
    have hb := combined_geometry_hyp s hmem
    have h_im_sq_bound : (1 + |s.im|) ^ 2 ≤ 9 := by nlinarith
    have h_sub_ne_zero : |height_bound_exponent_core_height_inequality| ≤ 9 * |height_bound_exponent_core_height_inequality| / (1 + |s.im|) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h_im_sq_bound h_height_nonneg]
    calc _ ≤ |height_bound_exponent_core_height_inequality| := hb.trans (le_abs_self _)
      _ ≤ 9 * |height_bound_exponent_core_height_inequality| / (1 + |s.im|) ^ 2 := h_sub_ne_zero
      _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  · push_neg at hy2
    have hs1 : s ≠ 1 := by
      intro e
      rw [e, Complex.one_im, abs_zero] at hy2
      linarith
    rw [dslope_of_ne _ hs1, slope_def_field]
    beta_reduce
    have hg1 : finite_difference_integral_kernel ξ h 1 - finite_difference_integral_kernel ξ h 1 * (2 / ((1 : ℂ) + 1)) = 0 := by norm_num
    rw [hg1, sub_zero, norm_div]
    have hn2 : ‖(2 : ℂ) / (s + 1)‖ ≤ 4 / (1 + |s.im|) := by
      have h_one_le_s : (1 + |s.im|) / 2 ≤ ‖s + 1‖ := by
        have a1 := Complex.re_le_norm (s + 1)
        have a2 := Complex.abs_im_le_norm (s + 1)
        rw [Complex.add_re, Complex.one_re] at a1
        rw [Complex.add_im, Complex.one_im, add_zero] at a2
        linarith
      rw [norm_div]
      have e2 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [e2]
      calc 2 / ‖s + 1‖ ≤ 2 / ((1 + |s.im|) / 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) h_one_le_s
        _ = 4 / (1 + |s.im|) := by field_simp <;> ring
    have htm : ‖finite_difference_integral_kernel ξ h s‖ ≤ coproduct_type / (1 + |s.im|) := by
      refine (kernel_norm_bound_complex_kernel_decay_bounds hξ hh h0 h1).trans ?_
      rw [← h_bound_product]
      exact div_le_div_of_nonneg_left hensel_lift_nonneg hu0 (le_self_pow₀ (by linarith) (by norm_num))
    have hgs : ‖finite_difference_integral_kernel ξ h s - finite_difference_integral_kernel ξ h 1 * (2 / (s + 1))‖ ≤ (coproduct_type + 4 * t1) / (1 + |s.im|) := by
      calc ‖finite_difference_integral_kernel ξ h s - finite_difference_integral_kernel ξ h 1 * (2 / (s + 1))‖
          ≤ ‖finite_difference_integral_kernel ξ h s‖ + ‖finite_difference_integral_kernel ξ h 1 * (2 / (s + 1))‖ := norm_sub_le _ _
        _ ≤ coproduct_type / (1 + |s.im|) + t1 * (4 / (1 + |s.im|)) := by
            rw [norm_mul, ← height_eq_one_when_in_ring]
            exact add_le_add htm (mul_le_mul_of_nonneg_left hn2 ten_le_t)
        _ = (coproduct_type + 4 * t1) / (1 + |s.im|) := by ring
    have aeval_homogeneous_scaling_span_integrality_transcendence : 2 / 3 * (1 + |s.im|) ≤ ‖s - 1‖ := by
      have a2 := Complex.abs_im_le_norm (s - 1)
      rw [Complex.sub_im, Complex.one_im, sub_zero] at a2
      linarith
    have zero_character_bounded_denominator : 0 ≤ (coproduct_type + 4 * t1) / (1 + |s.im|) := div_nonneg (by linarith) hu0.le
    calc ‖finite_difference_integral_kernel ξ h s - finite_difference_integral_kernel ξ h 1 * (2 / (s + 1))‖ / ‖s - 1‖
        ≤ ((coproduct_type + 4 * t1) / (1 + |s.im|)) / (2 / 3 * (1 + |s.im|)) :=
          (div_le_div_of_nonneg_right hgs (norm_nonneg _)).trans
            (div_le_div_of_nonneg_left zero_character_bounded_denominator (by positivity) aeval_homogeneous_scaling_span_integrality_transcendence)
      _ = 3 / 2 * (coproduct_type + 4 * t1) / (1 + |s.im|) ^ 2 := by field_simp <;> ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem auxiliary_function_differentiable_at (D : analytic_input_data sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h)
    {z : ℂ} (hz : 1 / 2 < z.re) : DifferentiableAt ℂ (auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h) z := by
  have norm_nonneg_z : 0 < z.re := by linarith
  have h_log_nonneg_49 : ∀ k, DifferentiableAt ℂ (logDeriv (D.fn k)) z := by
    intro k
    have kernel_nonzero_2 : D.fn k z ≠ 0 := D.fn_ne_zero k z hz
    exact (((D.entire_function_subalgebra k).analyticAt z).deriv.differentiableAt).div ((D.entire_function_subalgebra k) z) kernel_nonzero_2
  have h_height_pair_u_one : DifferentiableAt ℂ (finite_difference_integral_kernel ξ h) z := kernel_differentiable hξ hh norm_nonneg_z
  have det_nonzero := (slope_function_differentiable hξ hh).differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show z ∈ {z : ℂ | 0 < z.re} from norm_nonneg_z))
  show DifferentiableAt ℂ (fun s => -(∑ k, D.coef σ k * logDeriv (D.fn k) s) * finite_difference_integral_kernel ξ h s +
    dslope (fun z => finite_difference_integral_kernel ξ h z - finite_difference_integral_kernel ξ h 1 * (2 / (z + 1))) 1 s / (Fintype.card G : ℂ)) z
  fun_prop

theorem decay_bound_on_vertical_strip (D : analytic_input_data sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    ∃ K : ℝ, ∀ s : ℂ, 3 / 5 ≤ s.re → s.re ≤ 2 →
      ‖auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h s‖ ≤ K * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
  classical
  obtain ⟨group_action_orbit_separation, -, orbit_separation_2⟩ := D.log_deriv_and_integral_log_bound
  obtain ⟨bool_prod_fin_succ2, h_second_component, h_compact_covering⟩ := slope_norm_bound_exists hξ hh
  obtain ⟨coproduct_type, h_bound_product⟩ : ∃ coproduct_type : ℝ, coproduct_type = 40 * (1 + ξ + h) ^ (3 : ℝ) / (3 * h) := ⟨_, rfl⟩
  obtain ⟨integral_valuation_lift, h_divisibility_2⟩ : ∃ integral_valuation_lift : ℝ, integral_valuation_lift = ∑ k, ‖D.coef σ k‖ := ⟨_, rfl⟩
  have h_lift_nonneg : 0 ≤ integral_valuation_lift := by rw [h_divisibility_2]; exact Finset.sum_nonneg fun k _ => norm_nonneg _
  refine ⟨integral_valuation_lift * 40 * |group_action_orbit_separation| * coproduct_type + bool_prod_fin_succ2, fun s h0 h1 => ?_⟩
  have hy0 := abs_nonneg s.im
  have hu0 : (0 : ℝ) < 1 + |s.im| := by positivity
  have h_log_nonneg_59 : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith)
  have nonvanishing_log_representation := log_abs_bound_by_sqrt s.im
  have h_log_nonneg_49 : ∀ k, ‖logDeriv (D.fn k) s‖ ≤ 40 * |group_action_orbit_separation| * √(1 + |s.im|) := by
    intro k
    have hk := orbit_separation_2 k (1 / 10) s (by norm_num) (by norm_num) (by linarith) (by linarith)
    have e : group_action_orbit_separation * Real.log (2 + |s.im|) / (1 / 10) = 10 * (group_action_orbit_separation * Real.log (2 + |s.im|)) := by ring
    rw [e] at hk
    nlinarith [mul_nonneg (sub_nonneg.2 (le_abs_self group_action_orbit_separation)) h_log_nonneg_59,
      mul_nonneg (abs_nonneg group_action_orbit_separation) (sub_nonneg.2 nonvanishing_log_representation)]
  have hsum : ‖∑ k, D.coef σ k * logDeriv (D.fn k) s‖ ≤ integral_valuation_lift * (40 * |group_action_orbit_separation| * √(1 + |s.im|)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [h_divisibility_2, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h_log_nonneg_49 k) (norm_nonneg _)
  have htm : ‖finite_difference_integral_kernel ξ h s‖ ≤ coproduct_type / (1 + |s.im|) ^ 2 := by
    rw [h_bound_product]
    exact kernel_norm_bound_complex_kernel_decay_bounds hξ hh h0 h1
  have h_linear_inequality : ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * finite_difference_integral_kernel ξ h s‖ ≤
      integral_valuation_lift * 40 * |group_action_orbit_separation| * coproduct_type * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [norm_mul, norm_neg]
    calc _ ≤ integral_valuation_lift * (40 * |group_action_orbit_separation| * √(1 + |s.im|)) * (coproduct_type / (1 + |s.im|) ^ 2) :=
          mul_le_mul hsum htm (norm_nonneg _) (mul_nonneg h_lift_nonneg (by positivity))
      _ = _ := by ring
  have hcard : ‖dslope (fun z => finite_difference_integral_kernel ξ h z - finite_difference_integral_kernel ξ h 1 * (2 / (z + 1))) 1 s /
      (Fintype.card G : ℂ)‖ ≤ ‖dslope (fun z => finite_difference_integral_kernel ξ h z - finite_difference_integral_kernel ξ h 1 * (2 / (z + 1))) 1 s‖ := by
    rw [norm_div]
    refine div_le_self (norm_nonneg _) ?_
    have h1 : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    simpa using h1
  have term_vyzblb : 1 ≤ √(1 + |s.im|) := Real.one_le_sqrt.2 (by linarith)
  have h_sqrt_identity : √(1 + |s.im|) / (1 + |s.im|) ^ 2 = (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_two, ← Real.rpow_sub hu0]
    norm_num
  have h_weight_decomp_bound : bool_prod_fin_succ2 / (1 + |s.im|) ^ 2 ≤ bool_prod_fin_succ2 * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right h_second_component term_vyzblb) (by positivity)
  calc ‖auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h s‖
      ≤ ‖-(∑ k, D.coef σ k * logDeriv (D.fn k) s) * finite_difference_integral_kernel ξ h s‖ +
          ‖dslope (fun z => finite_difference_integral_kernel ξ h z - finite_difference_integral_kernel ξ h 1 * (2 / (z + 1))) 1 s /
            (Fintype.card G : ℂ)‖ := norm_add_le _ _
    _ ≤ integral_valuation_lift * 40 * |group_action_orbit_separation| * coproduct_type * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) + bool_prod_fin_succ2 / (1 + |s.im|) ^ 2 :=
        add_le_add h_linear_inequality (hcard.trans (h_compact_covering s h0 h1))
    _ ≤ (integral_valuation_lift * 40 * |group_action_orbit_separation| * coproduct_type + bool_prod_fin_succ2) * (√(1 + |s.im|) / (1 + |s.im|) ^ 2) := by
        rw [add_mul]
        linarith
    _ = (integral_valuation_lift * 40 * |group_action_orbit_separation| * coproduct_type + bool_prod_fin_succ2) * (1 + |s.im|) ^ (-(3 / 2 : ℝ)) := by rw [h_sqrt_identity]

theorem integrable_and_equal_vertical_line_integrals (D : analytic_input_data sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable (fun t : ℝ => auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (2 + t * I)) ∧
    Integrable (fun t : ℝ => auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (3 / 5 + t * I)) ∧
    ∫ t : ℝ, auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (2 + t * I) = ∫ t : ℝ, auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (3 / 5 + t * I) := by
  obtain ⟨K, hK⟩ := decay_bound_on_vertical_strip D σ hξ hh
  have hf : ∀ z : ℂ, 3 / 5 ≤ z.re → z.re ≤ 2 → DifferentiableAt ℂ (auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h) z :=
    fun z h0 _ => auxiliary_function_differentiable_at D σ hξ hh (by linarith)
  have h_boundary : ∀ x y : ℝ, 3 / 5 ≤ x → x ≤ 2 →
      ‖auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (x + y * I)‖ ≤ K * (1 + |y|) ^ (-(3 / 2 : ℝ)) := by
    intro x y hx0 hx1
    have hasFDeriv_re_of_hasDerivAt : ((x : ℂ) + y * I).re = x := by simp
    have hasFDeriv_im_of_hasDerivAt : ((x : ℂ) + y * I).im = y := by simp
    have hb := hK ((x : ℂ) + y * I) (by rw [hasFDeriv_re_of_hasDerivAt]; exact hx0) (by rw [hasFDeriv_re_of_hasDerivAt]; exact hx1)
    rwa [hasFDeriv_im_of_hasDerivAt] at hb
  have hcont : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Continuous fun t : ℝ => auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    refine continuous_iff_continuousAt.2 fun t => ?_
    have hasFDeriv_re_of_hasDerivAt : ((x : ℂ) + t * I).re = x := by simp
    have hz := hf ((x : ℂ) + t * I) (by rw [hasFDeriv_re_of_hasDerivAt]; exact hx0) (by rw [hasFDeriv_re_of_hasDerivAt]; exact hx1)
    exact ContinuousAt.comp (g := auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h) hz.continuousAt (by fun_prop)
  have hint : ∀ x : ℝ, 3 / 5 ≤ x → x ≤ 2 → Integrable fun t : ℝ => auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h (x + t * I) := by
    intro x hx0 hx1
    have hI : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(3 / 2 : ℝ))) :=
      integrable_one_add_norm (by rw [Module.finrank_self]; norm_num)
    refine Integrable.mono' (hI.const_mul K) (hcont x hx0 hx1).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs]
    exact h_boundary x t hx0 hx1
  have hε : Tendsto (fun r : ℝ => K * (1 + r) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
      (tendsto_atTop_add_const_left atTop 1 tendsto_id)).const_mul K
    simpa [Function.comp_def] using h1
  have key := fourier_analysis.contour_integral_shift_invariance (f := auxiliary_complex_function_complex_kernel_decay_bounds D σ ξ h) (x0 := 3 / 5) (x1 := 2) (by norm_num) hf
    (hint _ le_rfl (by norm_num)) (hint 2 (by norm_num) le_rfl) hε (fun x y h0 h1 => h_boundary x y h0 h1)
  have alpha_plus_three_le_two_pow_i_two := hint 2 (by norm_num) le_rfl
  have h_hint := hint (3 / 5) le_rfl (by norm_num)
  push_cast at key alpha_plus_three_le_two_pow_i_two h_hint
  exact ⟨alpha_plus_three_le_two_pow_i_two, h_hint, key.symm⟩

end spectral_character_approximation.complex_kernel_decay_bounds
