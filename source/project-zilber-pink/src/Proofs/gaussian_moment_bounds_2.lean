module

public import Proofs.empty_module_placeholder_3

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.gaussian_fourth_moment

private theorem quartic_lower_bound (z : ℝ) :
    z ^ 4 ≤ 3 / 2 * (Real.exp (2 * z) + Real.exp (-2 * z)) := by
  have h := Real.pow_div_factorial_le_exp _ (abs_nonneg (2 * z)) 4
  have := Real.exp_pos (2 * z); have := Real.exp_pos (-2 * z)
  rcases abs_cases (2 * z) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e, Nat.factorial] at h <;>
    ring_nf at * <;> nlinarith

private theorem z_fourth_power_integrable_gaussian : Integrable (fun z : ℝ => z ^ 4) (gaussianReal 0 1) :=
  integrable_pow_of_integrable_exp_mul two_ne_zero (integrable_exp_mul_gaussianReal 2)
    (integrable_exp_mul_gaussianReal (-2)) 4

private theorem gaussian_fourth_moment_bound_gaussian_fourth_moment : ∫ z, z ^ 4 ∂gaussianReal 0 1 ≤ 64 := by
  have hm (t : ℝ) : ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := 1)
  calc ∫ z, z ^ 4 ∂gaussianReal 0 1
      ≤ ∫ z, 3 / 2 * (Real.exp (2 * z) + Real.exp (-2 * z)) ∂gaussianReal 0 1 :=
        integral_mono z_fourth_power_integrable_gaussian (((hi 2).add (hi (-2))).const_mul _) quartic_lower_bound
    _ = 3 * Real.exp (1 + 1) := by
        rw [integral_const_mul, integral_add (hi 2) (hi (-2)), hm, hm]; norm_num; ring
    _ ≤ 64 := by rw [Real.exp_add]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]

private theorem max_abs_minus_rho_sq_bound {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) :
    max (|a| - ρ) 0 ^ 2 ≤ a ^ 4 / (16 * ρ ^ 2) := by
  have h : max (|a| - ρ) 0 ≤ a ^ 2 / (4 * ρ) := max_le (by
    rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (|a| - 2 * ρ), sq_abs a]) (by positivity)
  calc _ ≤ (a ^ 2 / (4 * ρ)) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h 2
    _ = a ^ 4 / (16 * ρ ^ 2) := by ring

theorem gaussian_quantile_distance_bound {L : Type*} [valued_complete_lattice L] {x : step_function_structure_entropy_decomposition_determinant L} {σ : ℝ}
    (law : x.measure_m_equals_opaque_constant = (gaussianReal 0 1).map fun z => σ * z)
    {ρ : ℝ≥0} (hρ : 0 < ρ) : dist x (x.is_rat_trunc ρ) ≤ 2 * σ ^ 2 / ρ := by
  have h_one_le_rho_2 : (0 : ℝ) < ρ := hρ
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared, law, integral_map (by fun_prop) (by fun_prop)]
  calc _ ≤ ∫ z, σ ^ 4 / (16 * ρ ^ 2) * z ^ 4 ∂gaussianReal 0 1 :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity)
          (z_fourth_power_integrable_gaussian.const_mul _)
          (ae_of_all _ fun z => (max_abs_minus_rho_sq_bound h_one_le_rho_2 (σ * z)).trans_eq (by ring))
    _ ≤ σ ^ 4 / (16 * ρ ^ 2) * 64 := by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left gaussian_fourth_moment_bound_gaussian_fourth_moment (by positivity)
    _ = (2 * σ ^ 2 / ρ) ^ 2 := by field_simp; ring

end entropy_decomposition_determinant.measure_minkowski_constructions.gaussian_fourth_moment
