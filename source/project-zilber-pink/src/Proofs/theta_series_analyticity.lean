import Mathlib
import Proofs.galois_matrix_data

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.GL.single_index_vector_analyticity

noncomputable section

open Filter Topology ideal_geometry_conjectures.F

theorem add_mul_single_index_vector_analyticity (a b : ℂ) : exp_decay_factor (a + b) = exp_decay_factor a * exp_decay_factor b := by
  unfold exp_decay_factor
  rw [mul_add, Complex.exp_add]

theorem theta_zero_x : exp_decay_factor 0 = 1 := by
  simp [exp_decay_factor]

theorem q_param_norm_formula (w : ℂ) : ‖exp_decay_factor w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  unfold exp_decay_factor
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem linear_map_analytic_single_index_vector_analyticity {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (w_is_grade_zero : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => L w.2.2) w_is_grade_zero := by
  have h := ((LinearMap.toContinuousLinearMap L).comp
    ((ContinuousLinearMap.snd ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt w_is_grade_zero
  exact h

theorem composed_analytic {r p N : ℕ} (L : (Fin N → ℂ) →ₗ[ℂ] ℂ)
    (w_is_grade_zero : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => exp_decay_factor (L w.2.2)) w_is_grade_zero := by
  show AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * L w.2.2)) w_is_grade_zero
  exact (analyticAt_const.mul (linear_map_analytic_single_index_vector_analyticity L w_is_grade_zero)).cexp'

theorem coordinate_projection_analytic_single_index_vector_analyticity {r p N : ℕ} (i : Fin r)
    (w_is_grade_zero : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.1 i) w_is_grade_zero := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).comp
    (ContinuousLinearMap.fst ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ)))).analyticAt w_is_grade_zero
  exact h

theorem parameter_field_analytic {r p N : ℕ} (i : Fin p)
    (w_is_grade_zero : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ)) :
    AnalyticAt ℂ (fun w : (Fin r → ℂ) × (Fin p → ℂ) × (Fin N → ℂ) => w.2.1 i) w_is_grade_zero := by
  have h := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin p => ℂ) i).comp
    ((ContinuousLinearMap.fst ℂ (Fin p → ℂ) (Fin N → ℂ)).comp
      (ContinuousLinearMap.snd ℂ (Fin r → ℂ) ((Fin p → ℂ) × (Fin N → ℂ))))).analyticAt w_is_grade_zero
  exact h

theorem linear_bound_with_pi (y a l b K C : ℝ) (hK : 0 ≤ K) (hl : l ≤ K)
    (hy : 1 + |C| + 2 * Real.pi * K ≤ y) (h : y ^ 2 < a + l + b) :
    -(2 * Real.pi * (a + b)) ≤ y * -C := by
  have hpi := Real.pi_gt_three
  have hy0 : 0 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have hy1 : 1 ≤ y := by linarith [abs_nonneg C, mul_nonneg (by linarith : (0:ℝ) ≤ 2 * Real.pi) hK]
  have h1 : y * (1 + |C| + 2 * Real.pi * K) ≤ y * y := mul_le_mul_of_nonneg_left hy hy0
  have h2 : 2 * Real.pi * K ≤ y * (2 * Real.pi * K) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) hK) hy1
  have h3 : C * y ≤ |C| * y := mul_le_mul_of_nonneg_right (le_abs_self C) hy0
  have h4 : y * y ≤ 2 * Real.pi * (y * y) := le_mul_of_one_le_left (mul_self_nonneg y) (by linarith)
  have h5 : 2 * Real.pi * (y * y - K) ≤ 2 * Real.pi * (a + b) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith

def trivial_data_with_rational_exponents {ℓ : ℕ} (obtain_laurent : ℕ → ℂ) (κ' : Fin ℓ → ℚ) : valid_params_probabilistic_independence_bounds ℓ where
  r := 0
  p := 1
  lam := fun _ _ => 0
  c := fun m _ => exp_decay_factor (obtain_laurent m)
  κ := fun _ => κ'
  c_is_nonzero := fun _ _ => Complex.exp_ne_zero _
  tendsto_lambda_real_valued := tendsto_const_nhds

def shifted_sequence_data {ℓ : ℕ} (q0 : ℕ → ℂ) (qs : ℂ) (h : Tendsto q0 good_element_structure_graded_factorization_step (𝓝 qs)) : valid_params_probabilistic_independence_bounds ℓ where
  r := 1
  p := 0
  lam := fun m _ => q0 m - qs
  c := fun _ _ => 1
  κ := fun _ _ => 0
  c_is_nonzero := fun _ _ => one_ne_zero
  tendsto_lambda_real_valued := tendsto_pi_nhds.mpr fun _ => by simpa using h.sub_const qs

theorem analytic_composition_bound_single_index_vector_analyticity {N ℓ : ℕ} (T : ℕ → ℝ) (hT : spectral_decomposition_core T) (S : finite_set_sequence_pair N ℓ) (hB : Base T S)
    (obtain_laurent : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (κ' : Fin ℓ → ℚ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hI : is_pull_family S (fun m x => auxiliary_structure_hypotheses_transcendence_flatness_framework T m < (obtain_laurent m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i).im)) :
    has_analytic_factorization T S (fun m x => φ (exp_decay_factor (obtain_laurent m + L x.1 + ∑ i, ((κ' i : ℚ) : ℂ) * x.2 i))) := by
  refine ⟨trivial_data_with_rational_exponents obtain_laurent κ', (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
    φ (w.2.1 0 * exp_decay_factor (L w.2.2))), ?_, ?_⟩
  · intro C
    obtain ⟨η, hη, h_eta_bound_2⟩ := hB
    have nonvanishing_log_representation : Tendsto (fun m => Real.log (T m)) good_element_structure_graded_factorization_step atTop :=
      Real.tendsto_log_atTop.comp hT.1
    filter_upwards [h_eta_bound_2, hI,
      nonvanishing_log_representation.eventually_ge_atTop (1 + |C| + 2 * Real.pi * ‖LinearMap.toContinuousLinearMap L‖)]
      with m b_le_approximation hIm h_support_finite_3
    intro x hx
    have analytic_approx_3 : 1 ≤ T m := hT.2 m
    have h_t_pos_2 : 0 < T m := by linarith
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_t_pos_2.le _)]
    intro j
    simp only [valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, trivial_data_with_rational_exponents]
    rw [← add_mul_single_index_vector_analyticity, q_param_norm_formula, Real.rpow_def_of_pos h_t_pos_2, Real.exp_le_exp, Complex.add_im]
    have ht : ‖x.1‖ ≤ 1 :=
      (b_le_approximation x hx).trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx_3 (by linarith))
    have h_exp_growth : (L x.1).im ≤ ‖LinearMap.toContinuousLinearMap L‖ := by
      calc (L x.1).im ≤ |(L x.1).im| := le_abs_self _
        _ ≤ ‖L x.1‖ := Complex.abs_im_le_norm _
        _ = ‖(LinearMap.toContinuousLinearMap L) x.1‖ := rfl
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * ‖x.1‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ‖LinearMap.toContinuousLinearMap L‖ * 1 := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
        _ = ‖LinearMap.toContinuousLinearMap L‖ := mul_one _
    have h_fx := hIm x hx
    rw [Complex.add_im, Complex.add_im] at h_fx
    unfold auxiliary_structure_hypotheses_transcendence_flatness_framework at h_fx
    exact linear_bound_with_pi _ _ _ _ _ _ (norm_nonneg _) h_exp_growth h_support_finite_3 h_fx
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 0 → ℂ) × (Fin 1 → ℂ) × (Fin N → ℂ) =>
          w.2.1 0 * exp_decay_factor (L w.2.2)) 0 = 0 := by simp
      exact AnalyticAt.comp_of_eq (hφ 0 (Metric.mem_ball_self one_pos))
        ((parameter_field_analytic 0 0).mul (composed_analytic L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [valid_params_probabilistic_independence_bounds.arg, valid_params_probabilistic_independence_bounds.nonunit_iff_valuation_lt_one, trivial_data_with_rational_exponents, one_mul]
      rw [add_mul_single_index_vector_analyticity, add_mul_single_index_vector_analyticity]
      ring_nf

theorem analytic_composition_zero_exponents {N ℓ : ℕ} (T : ℕ → ℝ) (hT : spectral_decomposition_core T) (S : finite_set_sequence_pair N ℓ)
    (obtain_laurent : ℕ → ℂ) (L : (Fin N → ℂ) →ₗ[ℂ] ℂ) (φ : ℂ → ℂ)
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 1))
    (hq : ∀ᶠ m in good_element_structure_graded_factorization_step, ‖exp_decay_factor (obtain_laurent m)‖ ≤ 1 / 2) :
    has_analytic_factorization T S (fun m x => φ (exp_decay_factor (obtain_laurent m + L x.1 +
      ∑ i, (((0 : Fin ℓ → ℚ) i : ℚ) : ℂ) * x.2 i))) := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ m in good_element_structure_graded_factorization_step, exp_decay_factor (obtain_laurent m) ∈ Metric.closedBall (0 : ℂ) (1 / 2) := by
    filter_upwards [hq] with m hm
    simpa using hm
  obtain ⟨qs, hqs, hlim⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).ultrafilter_le_nhds
    (Ultrafilter.map (fun m => exp_decay_factor (obtain_laurent m)) (hyperfilter ℕ))
    (by rw [Ultrafilter.coe_map]; exact Filter.le_principal_iff.mpr (Filter.mem_map.mpr homogeneous_form_eval_diophantine_approximation_main_2))
  have ht : Tendsto (fun m => exp_decay_factor (obtain_laurent m)) good_element_structure_graded_factorization_step (𝓝 qs) := by
    rw [Ultrafilter.coe_map] at hlim
    exact hlim
  have qs_in_ball : qs ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall] at hqs
    rw [Metric.mem_ball]
    linarith
  refine ⟨shifted_sequence_data (fun m => exp_decay_factor (obtain_laurent m)) qs ht, (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
    φ ((qs + w.1 0) * exp_decay_factor (L w.2.2))), ?_, ?_⟩
  · intro C
    refine Filter.Eventually.of_forall fun m x _ => ?_
    have h_t_pos_2 : 0 < T m := by linarith [hT.2 m]
    show ‖(shifted_sequence_data (fun m => exp_decay_factor (obtain_laurent m)) qs ht).nonunit_iff_valuation_lt_one m x.2‖ ≤ T m ^ (-C)
    rw [pi_norm_le_iff_of_nonneg (Real.rpow_nonneg h_t_pos_2.le _)]
    intro j
    exact j.elim0
  · refine ⟨?_, fun _ => 1, fun _ => one_ne_zero, ?_⟩
    · have h0 : (fun w : (Fin 1 → ℂ) × (Fin 0 → ℂ) × (Fin N → ℂ) =>
          (qs + w.1 0) * exp_decay_factor (L w.2.2)) 0 = qs := by simp [theta_zero_x]
      exact AnalyticAt.comp_of_eq (hφ qs qs_in_ball)
        ((analyticAt_const.add (coordinate_projection_analytic_single_index_vector_analyticity 0 0)).mul (composed_analytic L 0)) h0
    · refine Filter.Eventually.of_forall fun m x _ => Filter.Eventually.of_forall fun y => ?_
      simp only [valid_params_probabilistic_independence_bounds.arg, shifted_sequence_data, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, add_sub_cancel]
      rw [add_mul_single_index_vector_analyticity]

end

end ideal_geometry_conjectures.GL.single_index_vector_analyticity

namespace ideal_geometry_conjectures.GL

open ideal_geometry_conjectures.F

theorem main_result_namespace_gluing_data_and_stability : ideal_geometry_conjectures.GL.analytic_composition_statement := by
  intro N ℓ T hT S hB obtain_laurent L κ' φ hφ h
  rcases h with ⟨hκ, hq⟩ | hI
  · subst hκ
    exact single_index_vector_analyticity.analytic_composition_zero_exponents T hT S obtain_laurent L φ hφ hq
  · exact single_index_vector_analyticity.analytic_composition_bound_single_index_vector_analyticity T hT S hB obtain_laurent L κ' φ hφ hI

end ideal_geometry_conjectures.GL
