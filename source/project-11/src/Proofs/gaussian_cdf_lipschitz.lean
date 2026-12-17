import Proofs.prime_join_defect
import Proofs.lattice_val_measure
import Proofs.gaussian_measure_props
import Proofs.modular_lattice_metric

open scoped NNReal

noncomputable section

namespace multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
open entropy_decomposition_determinant valued_lattice

open MeasureTheory ProbabilityTheory Set

private theorem gaussian_real_ico_bound (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]

private theorem gaussian_kernel_lipschitz_bound {d b b' : ℝ} (hd : 0 < d) (h : b ≤ b') :
    |gaussian_tail_probability_entropy_decomposition_determinant d b - gaussian_tail_probability_entropy_decomposition_determinant d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have h_set_eq_singleton : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [mem_ofPred_eq, mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Ico_union_Ici_eq_Ici homogeneous_poly_eval_bound_galois_valuation_analytic_structure]
    exact measure_union (disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : gaussian_tail_probability_entropy_decomposition_determinant d b - gaussian_tail_probability_entropy_decomposition_determinant d b' = (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [gaussian_tail_probability_entropy_decomposition_determinant, h_set_eq_singleton, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sub_nonneg.2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussian_real_ico_bound _ _)).trans (le_of_eq ?_)
  field_simp

theorem gaussian_cdf_is_lipschitz : gaussian_cdf_lipschitz := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact gaussian_kernel_lipschitz_bound hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact gaussian_kernel_lipschitz_bound hd h

theorem gaussian_step_value_equals_cdf : gaussian_step_value_gaussian_prime_sum_bounds := by
  intro L _ y v _ law c
  have scale : (gaussianReal 0 1).map (Real.sqrt v * ·) = gaussianReal 0 v := by
    convert gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt v) using 2
    · simp
    · ext
      simp
  rw [← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
    gaussian_tail_probability_entropy_decomposition_determinant]
  rfl

theorem gaussian_step_distance_bound_instance : gaussian_step_distance_bound_gaussian_prime_sum_bounds := by
  intro L _ x w v e r b boolean_component_weight hr law hd
  have integrality_under_hasse_derivative_property : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast boolean_component_weight)
  have complex_sign_to_zmod2 := gaussian_step_value_equals_cdf L w v boolean_component_weight law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul v.coe_nonneg]
  have distance_p1X_2L : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    rw [rel, inf_eq_right.2 (w.anti (by linarith)), complex_sign_to_zmod2, complex_sign_to_zmod2, e1]
    have h := gaussian_cdf_is_lipschitz (Real.sqrt v) (a - r) a integrality_under_hasse_derivative_property
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have trace_inequality_monotone : ∀ (p q : step_function_structure_entropy_decomposition_determinant L) (a : ℝ), dist p q ≤ e →
      rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := step_function_structure_entropy_decomposition_determinant.step_distance_lower_bound p q a hr
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ dist_nonneg h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 := (rel_triangle_inequality_modular_lattice_metric_3 _ (w.step (b - r)) _).trans (add_le_add (trace_inequality_monotone x w b hd) (distance_p1X_2L b))
  have t := rel_triangle_inequality_modular_lattice_metric_3 (w.step b) (w.step (b + r)) (x.step b)
  have c2 := trace_inequality_monotone w x (b + r) (by rwa [dist_comm])
  have g2 := distance_p1X_2L (b + r)
  rw [add_sub_cancel_right] at c2 g2
  rw [symmetric_rel_decomposition, mul_div_assoc]
  linarith

theorem reduced_gaussian_step_distance_bound_instance : reduced_gaussian_step_distance_bound :=
  fun A P y w v e r b boolean_component_weight hr law hd =>
    gaussian_step_distance_bound_instance _ (A.res_functorial_map P y) w v e r b boolean_component_weight hr law hd

end multivariate_polynomial_homogeneous.gaussian_prime_sum_bounds
