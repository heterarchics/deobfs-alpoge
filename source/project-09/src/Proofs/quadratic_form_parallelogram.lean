import Proofs.viscosity_solution_equiv

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation.quadratic_form_and_circle_average

open bounded_height_framework.main_multivariable_approximation

variable {N n : ℕ}

private lemma norm_sq_smul_norm_sq_properties_and_scaling (c : ℂ) (V : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (c • V) = ‖c‖ ^ 2 * squared_norm_sum_main_multivariable_approximation V := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma parallelogram_law_quadratic_form_and_circle_average (W V : complex_vector_main_multivariable_approximation N) : squared_norm_sum_main_multivariable_approximation (W + V) + squared_norm_sum_main_multivariable_approximation (W - V) = 2 * squared_norm_sum_main_multivariable_approximation W + 2 * squared_norm_sum_main_multivariable_approximation V := by
  simp only [squared_norm_sum_main_multivariable_approximation, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := parallelogram_law_with_norm ℝ (W i) (V i)
  simp only [sq]
  linarith

private lemma parallelogram_law_complex (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := parallelogram_law_with_norm ℝ a b
  simp only [sq]
  linarith

theorem pairing_scalar_invariance (y V : complex_vector_main_multivariable_approximation N) (c : ℂ) : normalized_schur_complement y (c • V) = ‖c‖ ^ 2 * normalized_schur_complement y V := by
  simp only [normalized_schur_complement, norm_sq_smul_norm_sq_properties_and_scaling, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma quadratic_form_parallelogram (y W V : complex_vector_main_multivariable_approximation N) :
    normalized_schur_complement y (W + V) + normalized_schur_complement y (W - V) = 2 * normalized_schur_complement y W + 2 * normalized_schur_complement y V := by
  have hn := parallelogram_law_quadratic_form_and_circle_average W V
  have hd := parallelogram_law_complex (star y ⬝ᵥ W) (star y ⬝ᵥ V)
  rw [← dotProduct_add, ← dotProduct_sub] at hd
  simp only [normalized_schur_complement, div_eq_mul_inv]
  linear_combination (squared_norm_sum_main_multivariable_approximation y * (squared_norm_sum_main_multivariable_approximation y ^ 2)⁻¹) * hn - (squared_norm_sum_main_multivariable_approximation y ^ 2)⁻¹ * hd

private lemma quadratic_form_continuous_quadratic_form_and_circle_average (y : complex_vector_main_multivariable_approximation N) : Continuous fun V : complex_vector_main_multivariable_approximation N => normalized_schur_complement y V := by
  unfold normalized_schur_complement squared_norm_sum_main_multivariable_approximation
  refine Continuous.div_const (Continuous.sub ?_ ?_) _
  · exact continuous_const.mul (continuous_finsetSum _ fun i _ => ((continuous_apply i).norm).pow 2)
  · exact ((Continuous.dotProduct continuous_const continuous_id).norm).pow 2

private lemma circle_average_negation_invariant (f : ℂ → ℝ) (s : ℝ) :
    Real.circleAverage (fun t => f (-t)) 0 s = Real.circleAverage f 0 s := by
  have h : ∀ θ : ℝ, circleMap 0 s (θ + Real.pi) = -circleMap 0 s θ := by
    intro θ
    simp only [circleMap, zero_add]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [Real.circleAverage_eq_integral_add Real.pi (f := f), Real.circleAverage_def]
  simp_rw [h]

theorem circle_average_quadratic_expansion (y W U : complex_vector_main_multivariable_approximation N) (s : ℝ) :
    CircleIntegrable (fun t : ℂ => normalized_schur_complement y (W + t • U)) 0 s ∧
    Real.circleAverage (fun t : ℂ => normalized_schur_complement y (W + t • U)) 0 s = normalized_schur_complement y W + s ^ 2 * normalized_schur_complement y U := by
  set f : ℂ → ℝ := fun t => normalized_schur_complement y (W + t • U) with hf
  have hcont : Continuous f := (quadratic_form_continuous_quadratic_form_and_circle_average y).comp (continuous_const.add (continuous_id.smul continuous_const))
  have hint : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g 0 s := fun g hg =>
    hg.continuousOn.circleIntegrable'
  refine ⟨hint f hcont, ?_⟩
  have hsum : Real.circleAverage (fun t => f t + f (-t)) 0 s = 2 * normalized_schur_complement y W + 2 * s ^ 2 * normalized_schur_complement y U := by
    refine Real.circleAverage_const_on_circle fun t ht => ?_
    have height_one_spectrum_of_maximal : ‖t‖ = |s| := by simpa using ht
    have h1 : f (-t) = normalized_schur_complement y (W - t • U) := by simp only [hf, neg_smul, ← sub_eq_add_neg]
    rw [h1, hf]
    simp only
    rw [quadratic_form_parallelogram, pairing_scalar_invariance, height_one_spectrum_of_maximal, sq_abs]
    ring
  rw [Real.circleAverage_fun_add (hint f hcont) (hint (fun t => f (-t)) (hcont.comp continuous_neg)),
    circle_average_negation_invariant f s] at hsum
  linarith

theorem circle_average_bound_quadratic_form_and_circle_average {y W U : complex_vector_main_multivariable_approximation N} {c e : ℂ → ℝ} {s ε G θ c₀ e₀ K₁ K₂ : ℝ} (hε : 0 ≤ ε)
    (hc : CircleIntegrable c 0 s) (he : CircleIntegrable e 0 s)
    (cl_plus_aj_bound : ∀ t ∈ sphere (0 : ℂ) |s|, normalized_schur_complement y (W + t • U) - c t - ε * e t ≤ G + θ)
    (h_circle_avg_bound : Real.circleAverage c 0 s ≤ c₀ + s ^ 2 * K₁) (h_circle_avg_bound_2 : Real.circleAverage e 0 s ≤ e₀ + s ^ 2 * K₂) :
    normalized_schur_complement y W + s ^ 2 * normalized_schur_complement y U - c₀ - s ^ 2 * K₁ - ε * (e₀ + s ^ 2 * K₂) ≤ G + θ := by
  obtain ⟨hf, h_majorant_bound⟩ := circle_average_quadratic_expansion y W U s
  have circle_integrable_2 : CircleIntegrable (fun t => ε * e t) 0 s := by
    exact IntervalIntegrable.const_mul he ε
  have hfc : CircleIntegrable (fun t => normalized_schur_complement y (W + t • U) - c t) 0 s := hf.sub hc
  have hg : CircleIntegrable (fun t => normalized_schur_complement y (W + t • U) - c t - ε * e t) 0 s := hfc.sub circle_integrable_2
  have hle := Real.circleAverage_mono_on_of_le_circle hg cl_plus_aj_bound
  rw [Real.circleAverage_fun_sub hfc circle_integrable_2, Real.circleAverage_fun_sub hf hc, h_majorant_bound] at hle
  have aeval_homogeneous_scaling_span_integrality_transcendence : Real.circleAverage (fun t => ε * e t) 0 s = ε * Real.circleAverage e 0 s := by
    simpa only [smul_eq_mul] using Real.circleAverage_fun_smul (a := ε) (f := e) (c := 0) (R := s)
  rw [aeval_homogeneous_scaling_span_integrality_transcendence] at hle
  have := mul_le_mul_of_nonneg_left h_circle_avg_bound_2 hε
  linarith

end bounded_height_framework.main_multivariable_approximation.quadratic_form_and_circle_average
