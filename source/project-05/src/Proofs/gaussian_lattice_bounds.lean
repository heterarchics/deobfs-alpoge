import Proofs.gaussian_step_distance_bounds
import Proofs.distinguished_subset
import Proofs.lattice_val_measure
import Proofs.gaussian_measure_props
import Proofs.modular_lattice_metric

open MeasureTheory
open scoped NNReal

noncomputable section

namespace bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
open entropy_decomposition_determinant

private theorem gaussian_step_value_rational_projection_lattice_bounds {L : Type*} [valued_complete_lattice L] {y : step_function_structure_entropy_decomposition_determinant L} {d t : ℝ} (pos : 0 < t)
    (law : y.C_measure_equals = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gaussian_tail_probability_entropy_decomposition_determinant (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici, gaussian_tail_probability_entropy_decomposition_determinant]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]

open entropy_decomposition_determinant.valued_lattice

theorem cross_sum_definition_holds : cross_sum_definition := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := gaussian_step_value_rational_projection_lattice_bounds (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h

theorem double_implication_chain_holds : quadratic_form_bound_implies_efficient_domain := by
  intro hT hV L _ x w v e r b boolean_component_weight hr law hd
  have integrality_under_hasse_derivative_property : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast boolean_component_weight)
  have complex_sign_to_zmod2 := hV L w v boolean_component_weight law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have distance_p1X_2L : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, complex_sign_to_zmod2, complex_sign_to_zmod2, e1]
    have h := hT (Real.sqrt v) (a - r) a integrality_under_hasse_derivative_property
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have trace_inequality_monotone : ∀ (p q : step_function_structure_entropy_decomposition_determinant L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤ (e / r) ^ 2 := by
    intro p q a h
    have c := step_function_structure_entropy_decomposition_determinant.step_distance_lower_bound p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (rel_triangle_inequality_modular_lattice_metric_3 _ (w.step (b - r)) _).trans (add_le_add (trace_inequality_monotone x w b hd) (distance_p1X_2L b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := rel_triangle_inequality_modular_lattice_metric_3 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := trace_inequality_monotone w x (b + r) (by rwa [dist_comm])
    have g2 := distance_p1X_2L (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [symmetric_rel_decomposition, mul_div_assoc]
  linarith

end bounded_height_framework.E.strong_approximation_and_wronskian_axioms_bundle
