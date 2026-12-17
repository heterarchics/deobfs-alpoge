module
public import Proofs.submodule_filtration_basis
public import Proofs.submodule_lattice_ops

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem det_nonzero_one_point (s : OnePoint K) : (one_point_matrix_matrix_step_filtration_foundations s).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero

theorem smul_z_component (c : pair_with_step_bound M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem smul_z_prime_component (c : pair_with_step_bound M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem nnreal_smul_eval_comm {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.translate_step a = ((n : ℝ≥0) • x).translate_step (n * a) := by
  have h0 : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  have h1 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  ext b
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h0, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h0]
  push_cast
  field_simp

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) {c c' : pair_with_step_bound M}
include hg

theorem bilinear_congr_z (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.proj_map_x g c' = 𝔟.proj_map_x g c :=
  integral_element_structure.map_invariant_under_z_shift hg 𝔟 c hg (a := 1) (one_smul _ _).symm c' 0 (by simp [hz]) (by simp [hz'])

omit hg in
theorem bilinear_gl_action_equiv [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : pair_with_step_bound M) :
    (𝔟.gamma_order_equiv γ).proj_map_x (one_point_matrix_matrix_step_filtration_foundations s) c = 𝔟.proj_map_x (one_point_matrix_matrix_step_filtration_foundations (γ • s)) c := by
  have h_diag_bound_2 := (γ.isUnit.map Matrix.detMonoidHom).ne_zero
  have hγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 ≠ 0 := by rwa [← Matrix.det_fin_two]
  have h1 : -(γ 1 0 * γ 0 1) + γ 0 0 * γ 1 1 ≠ 0 := by rwa [neg_add_eq_sub, mul_comm (γ 1 0)]
  have h2 : -(γ 1 0 * γ 0 1) + γ 1 1 * γ 0 0 ≠ 0 := by
    rwa [neg_add_eq_sub, mul_comm (γ 1 0), mul_comm (γ 1 1)]
  obtain ⟨a, ha⟩ : ∃ a : K,
      one_point_matrix_matrix_step_filtration_foundations s 0 = a • (one_point_matrix_matrix_step_filtration_foundations (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 := by
    cases s with
    | infty =>
      rw [OnePoint.smul_infty_eq_ite]
      by_cases h : γ 1 0 = 0
      · have : γ 1 1 ≠ 0 := fun h' => hγ (by simp [h, h'])
        refine ⟨(γ 1 1)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [one_point_matrix_matrix_step_filtration_foundations, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h, this]
      · refine ⟨-γ 1 0 / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [one_point_matrix_matrix_step_filtration_foundations, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        linear_combination -(mul_inv_cancel₀ h1)
    | coe k =>
      rw [OnePoint.smul_some_eq_ite]
      by_cases h : γ 1 0 * k + γ 1 1 = 0
      · have ht : γ 1 1 = -(γ 1 0 * k) := by linear_combination h
        have : γ 1 0 ≠ 0 := fun h' => hγ (by simp [ht, h'])
        refine ⟨(γ 1 0)⁻¹, ?_⟩
        ext j
        fin_cases j <;> simp [one_point_matrix_matrix_step_filtration_foundations, Matrix.vecMul, dotProduct, Fin.sum_univ_two, ht, this]
      · have hk : k * γ 1 0 + γ 1 1 ≠ 0 := by rwa [mul_comm]
        refine ⟨(γ 1 0 * k + γ 1 1) / (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0), ?_⟩
        ext j
        fin_cases j <;> simp [one_point_matrix_matrix_step_filtration_foundations, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h] <;>
          field_simp
        exacts [by linear_combination -(mul_inv_cancel₀ h2), by linear_combination k * mul_inv_cancel₀ h2]
  rw [← integral_element_structure.bilinear_gl_action_equiv (det_nonzero_one_point (γ • s)) 𝔟 c γ]
  exact integral_element_structure.map_invariant_under_z_shift (by rw [Matrix.det_mul]; exact mul_ne_zero (det_nonzero_one_point _) h_diag_bound_2) _ c (det_nonzero_one_point s) ha c 0
    (by simp) (by simp)

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
