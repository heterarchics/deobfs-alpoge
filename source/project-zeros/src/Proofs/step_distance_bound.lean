module

public import Proofs.joint_measure_shifts
public import Proofs.step_function_energy

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension.uniform_exponent_and_approximation_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds

theorem step_distance_bound_step_finset_membership_invariance {𝔏 : Type*} [valued_complete_lattice 𝔏] {x y : step_function_structure_entropy_decomposition_determinant 𝔏} {ρ c : ℝ} (hρ : 0 ≤ ρ)
    (hx : step_function_threshold_probabilistic_independence_bounds x ρ) (hy : y.step_mean = 0) (hc : ∀ a, inner_product_form y (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)).is_rat_of ≤ c) :
    inner_product_form y x ≤ 2 * ρ * c := by
  have existence_special_eigenvector : ∀ a, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) y ≤ c := by
    intro a
    have h1 := hc a
    rw [step_function_structure_entropy_decomposition_determinant.is_rat_of, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, hy, mul_zero, add_zero] at h1
    rwa [inner_symm_normed_cone_structure]
  rw [inner_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.step_integral_formula_orthogonal_pair_lattice_steps_2 hρ hx.1 hx.2 y, hy, mul_zero, zero_add]
  have hle : (-ρ) ≤ ρ := by linarith
  calc ∫ a in -ρ..ρ, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (x.step a)) y ≤ ∫ _a in -ρ..ρ, c :=
        intervalIntegral.integral_mono_on hle (step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_3 x y (-ρ) ρ)
          intervalIntegrable_const fun a _ => existence_special_eigenvector a
    _ = 2 * ρ * c := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

end spectral_character_approximation.matroid_extension.uniform_exponent_and_approximation_bounds
