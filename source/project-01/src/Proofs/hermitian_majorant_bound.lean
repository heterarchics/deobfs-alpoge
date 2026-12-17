import Proofs.cone_bound_implication_chain
import Proofs.analytic_unit_ball
import Proofs.smoothness_constrained_energy
import Proofs.quadratic_form_convexity
import Proofs.hermitian_form_construction

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain

private lemma linear_combination_abs_bound {a κ q f l b : ℝ} (hf : 0 ≤ f) (hq : |q| ≤ b * f) (hl : |l| ≤ b * f) :
    |a * q - κ * f + l| ≤ (|b| + |a| * |b| + |κ|) * f := by
  have hb : b * f ≤ |b| * f := mul_le_mul_of_nonneg_right (le_abs_self b) hf
  have h1 : |a * q| ≤ |a| * (|b| * f) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq.trans hb) (abs_nonneg a)
  have h2 : |κ * f| = |κ| * f := by rw [abs_mul, abs_of_nonneg hf]
  calc |a * q - κ * f + l| ≤ |a * q| + |κ * f| + |l| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |a| * (|b| * f) + |κ| * f + |b| * f := by rw [h2]; linarith
    _ = _ := by ring

theorem prop_c_hermitian_manifold_instance : prop_c_cone_bound_implication_chain := by
  intro hL hG h_weight_bound_8 h_regularization N n C δ φ hφ
  refine ⟨⟨fun y => hermitian_form_representation.hermitian_form_from_quadratic fun V => C.eval_2 δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X c z hX hc hB =>
    constrained_energy_smoothness.cont_diff2_constrained_energy hL h_weight_bound_8 C δ hφ X c z hX hc hB, fun X c hX hc hB => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => hermitian_form_representation.hermitian_form_continuous C δ hφ V
    unfold hermitian_form_representation.hermitian_form_from_quadratic
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, group_convolution_form⟩ := hermitian_form_representation.hermitian_matrix_existence hL h_weight_bound_8 C δ hφ hy
    have hq : Matrix.of (hermitian_form_representation.hermitian_form_from_quadratic fun V => C.eval_2 δ φ y V) = A := by
      rw [← hermitian_form_representation.hermitian_matrix_reconstruction hA]; congr 2; funext V; exact group_convolution_form V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (hermitian_form_representation.hermitian_form_from_quadratic fun V => C.eval_2 δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.eval_2 δ φ y V = product_upper_set (Matrix.of (hermitian_form_representation.hermitian_form_from_quadratic fun V => C.eval_2 δ φ y V)) V
      rw [hq, group_convolution_form]
  · obtain ⟨b, hb⟩ := quadratic_form_defect_bounds.uniform_bound_exists_multivariable_power_series_bounds hL h_weight_bound_8 h_regularization C hφ
    set κ : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ
    have h_place_height_2 : b ≤ |b| + |1 + δ| * |b| + |κ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg κ, le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |κ|, fun y hy => ?_⟩
    obtain ⟨h_orthogonality, hV⟩ := hb y hy
    refine ⟨h_orthogonality.trans h_place_height_2, fun V => ⟨?_, ?_, fun c a hc => quadratic_form_defect_bounds.convex_function_scale_invariance hL h_weight_bound_8 C δ hφ hy V hc a⟩⟩
    · have hf : 0 ≤ normalized_schur_complement y V := (((h_weight_bound_8 N 0).2 y hy.1).2 V).2.1
      exact linear_combination_abs_bound hf (hV V).1 (hV V).2
    · have hf : 0 ≤ normalized_schur_complement y V := (((h_weight_bound_8 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right h_place_height_2 hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => C.weighted_log_potential δ φ (X t) (c t)) z := fun z hz =>
      (constrained_energy_smoothness.cont_diff2_constrained_energy hL h_weight_bound_8 C δ hφ X c z (hX z hz) (hc z hz)
        (analytic_continuity_and_localization.analytic_relation_holds_nearby h_weight_bound_8 C.toPair hX hc hB hz)).1
    rw [hG.1 _ hu, kahler_pair.weighted_log_integral]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(constrained_energy_smoothness.cont_diff2_constrained_energy hL h_weight_bound_8 C δ hφ X c z (hX z hz') (hc z hz')
        (analytic_continuity_and_localization.analytic_relation_holds_nearby h_weight_bound_8 C.toPair hX hc hB hz')).2]

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain
