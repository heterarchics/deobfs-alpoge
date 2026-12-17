module

public import Proofs.gaussian_measure_approximation
public import Proofs.shift_measure_integrability

@[expose] public section

open MeasureTheory ProbabilityTheory
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space

theorem bivariate_gaussian_invariant_under_symmetric_conditions {p q r p' q' r' : ℝ} (h₁ : p ^ 2 = p' ^ 2) (h₂ : p * q = p' * q')
    (h₃ : q ^ 2 + r ^ 2 = q' ^ 2 + r' ^ 2) (a b : ℝ) : bivariate_gaussian_probability p q r a b = bivariate_gaussian_probability p' q' r' a b := by
  have law : gaussian_triangular_measure p q r = gaussian_triangular_measure p' q' r' := by
    refine bivariate_measure_uniqueness_from_positive_mgf (correlated_gaussian_mgf_finite _ _ _) (correlated_gaussian_mgf_finite _ _ _) fun s _ t _ => ?_
    rw [correlated_gaussian_mgf_formula, correlated_gaussian_mgf_formula]
    congr 2
    linear_combination s ^ 2 * h₁ + 2 * s * t * h₂ + t ^ 2 * h₃
  rw [← quadrant_measure_formula, law, quadrant_measure_formula]

theorem integral_first_component_squared (p q r : ℝ) : ∫ z, z.1 ^ 2 ∂gaussian_triangular_measure p q r = p ^ 2 := by
  have h := variance_of_difference p 0 0
  rw [gaussian_triangular_integral_change_of_vars _ _ _ (by fun_prop)] at h ⊢
  simpa using h

theorem integral_second_component_squared (p q r : ℝ) : ∫ z, z.2 ^ 2 ∂gaussian_triangular_measure p q r = q ^ 2 + r ^ 2 := by
  have h := variance_of_difference 0 q r
  rw [gaussian_triangular_integral_change_of_vars _ _ _ (by fun_prop)] at h ⊢
  simpa only [zero_mul, zero_sub, neg_sq] using h

theorem step_function_structure_entropy_decomposition_determinant.step_infimum_determines_moments {L : Type*} [valued_complete_lattice L] {x y : step_function_structure_entropy_decomposition_determinant L} {p q r : ℝ}
    (h : ∀ a b, val (x.step a ⊓ y.step b) = bivariate_gaussian_probability p q r a b) :
    norm_from_origin x ^ 2 = p ^ 2 ∧ inner_product_form x y = p * q ∧ norm_from_origin y ^ 2 = q ^ 2 + r ^ 2 := by
  have law : step_function_structure_entropy_decomposition_determinant.joint_step_measure x y = gaussian_triangular_measure p q r :=
    step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => (quadrant_measure_formula p q r a b).trans (h a b).symm
  have fst : norm_from_origin x ^ 2 = p ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, ← step_function_structure_entropy_decomposition_determinant.coupling_fst_map_eq x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_first_component_squared]
  have snd : norm_from_origin y ^ 2 = q ^ 2 + r ^ 2 := by
    rw [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, ← step_function_structure_entropy_decomposition_determinant.coupling_snd_map_eq x y, integral_map (by fun_prop) (by fun_prop), law,
      integral_second_component_squared]
  refine ⟨fst, ?_, snd⟩
  rw [inner_product_form, fst, snd, step_function_structure_entropy_decomposition_determinant.rep_distance_squared, law, variance_of_difference]
  ring

end entropy_decomposition_determinant
