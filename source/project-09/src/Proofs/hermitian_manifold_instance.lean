import Proofs.viscosity_solution_equiv
import Proofs.quadratic_form_convexity
import Proofs.hermitian_form_quadratic
import Proofs.cone_condition_continuity
import Proofs.second_derivative_smoothness

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework.main_multivariable_approximation

theorem prop_c_hermitian_manifold_instance : prop_c_cone_bound_implication_chain := by
  intro hL hG h_weight_bound_3 h_regularization N n C δ φ hφ
  refine ⟨⟨fun y => hermitian_form_quadratic.hermitian_form_from_quadratic fun V => C.submodule_x δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X B z hX hB hF =>
    second_derivative_smoothness.second_derivative_of_composed_functional hL h_weight_bound_3 C δ hφ X B z hX hB hF, fun X B hX hB hF => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => hermitian_form_quadratic.hermitian_form_continuous C δ hφ V
    unfold hermitian_form_quadratic.hermitian_form_from_quadratic
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, group_convolution_form⟩ := hermitian_form_quadratic.hermitian_matrix_existence hL h_weight_bound_3 C δ hφ hy
    have hq : Matrix.of (hermitian_form_quadratic.hermitian_form_from_quadratic fun V => C.submodule_x δ φ y V) = A := by
      rw [← hermitian_form_quadratic.hermitian_matrix_reconstruction hA]; congr 2; funext V; exact group_convolution_form V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (hermitian_form_quadratic.hermitian_form_from_quadratic fun V => C.submodule_x δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.submodule_x δ φ y V = product_upper_set (Matrix.of (hermitian_form_quadratic.hermitian_form_from_quadratic fun V => C.submodule_x δ φ y V)) V
      rw [hq, group_convolution_form]
  · obtain ⟨b, hb⟩ := quadratic_form_convexity.inverse_bounded hL h_weight_bound_3 h_regularization C hφ
    have h_place_height : b ≤ |b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg ((n : ℝ) + 1 - δ), le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ|, fun y hy => ?_⟩
    obtain ⟨h_orthogonality, hV⟩ := hb y hy
    refine ⟨h_orthogonality.trans h_place_height, fun V => ⟨?_, ?_, fun c a hc => quadratic_form_convexity.convex_function_scale_invariance hL h_weight_bound_3 C δ hφ hy V hc a⟩⟩
    · obtain ⟨hK, hl⟩ := hV V
      have hf : 0 ≤ normalized_schur_complement y V := (((h_weight_bound_3 N 0).2 y hy.1).2 V).2.1
      unfold cone_with_dual_gauss_kernel.submodule_x
      calc |(1 + δ) * product_upper_set (Matrix.of (C.cone_connection_matrix y)) V - ((n : ℝ) + 1 - δ) * normalized_schur_complement y V + complex_hessian_quadratic_form_main_multivariable_approximation φ y V|
          ≤ |1 + δ| * |product_upper_set (Matrix.of (C.cone_connection_matrix y)) V| + |(n : ℝ) + 1 - δ| * normalized_schur_complement y V + |complex_hessian_quadratic_form_main_multivariable_approximation φ y V| := by
            have h1 := abs_add_le ((1 + δ) * product_upper_set (Matrix.of (C.cone_connection_matrix y)) V - ((n : ℝ) + 1 - δ) * normalized_schur_complement y V)
              (complex_hessian_quadratic_form_main_multivariable_approximation φ y V)
            have h2 := abs_sub ((1 + δ) * product_upper_set (Matrix.of (C.cone_connection_matrix y)) V) (((n : ℝ) + 1 - δ) * normalized_schur_complement y V)
            rw [abs_mul, abs_mul, abs_of_nonneg hf] at h2
            linarith
        _ ≤ |1 + δ| * (b * normalized_schur_complement y V) + |(n : ℝ) + 1 - δ| * normalized_schur_complement y V + b * normalized_schur_complement y V := by
            gcongr
        _ ≤ _ := by
            nlinarith [abs_nonneg (1 + δ), le_abs_self b, mul_nonneg (abs_nonneg (1 + δ)) hf,
              mul_le_mul_of_nonneg_left (le_abs_self b) (mul_nonneg (abs_nonneg (1 + δ)) hf)]
    · have hf : 0 ≤ normalized_schur_complement y V := (((h_weight_bound_3 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right h_place_height hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => weighted_log_potential δ φ (X t) (B t)) z := fun z hz =>
      (second_derivative_smoothness.second_derivative_of_composed_functional hL h_weight_bound_3 C δ hφ X B z (hX z hz) (hB z hz)
        (cone_condition_continuity.eventually_frame_linear_independent h_weight_bound_3 C.toCone hX hB hF hz)).1
    rw [hG.1 _ hu, cone_with_dual_gauss_kernel.weighted_log_integral]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(second_derivative_smoothness.second_derivative_of_composed_functional hL h_weight_bound_3 C δ hφ X B z (hX z hz') (hB z hz')
        (cone_condition_continuity.eventually_frame_linear_independent h_weight_bound_3 C.toCone hX hB hF hz')).2]

end bounded_height_framework.main_multivariable_approximation
