module

public import Proofs.basis_transform_filtration
public import Proofs.submodule_lattice_operations

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub
namespace matrix_step_filtration_foundations.monotone_retraction_generator
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem det_ne_zero_2 (s : OnePoint K) : (one_point_to_matrix_matrix_step_filtration_foundations s).det ≠ 0 := by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero

theorem smul_z_component (c : pair_with_step_bound M) (n : ℕ) : (c.smul n).z = (n : ℝ≥0) • c.z := rfl
theorem smul_z_prime_component (c : pair_with_step_bound M) (n : ℕ) : (c.smul n).z' = (n : ℝ≥0) • c.z' := rfl

theorem smul_commute_monotone_retraction_generator {n : ℕ} (hn : n ≠ 0) (x : M.F) (a : ℝ) :
    (n : ℝ≥0) • x.bounded_shift a = ((n : ℝ≥0) • x).bounded_shift (n * a) := by
  have hn' : (n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hn'' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  ext b
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hn', step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div hn', NNReal.coe_natCast, sub_div,
    mul_div_cancel_left₀ a hn'']

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : integral_element_structure M) {c c' : pair_with_step_bound M}
include hg

theorem congr_on_z_components (hz : c'.z = c.z) (hz' : c'.z' = c.z') : 𝔟.proj_map_x g c' = 𝔟.proj_map_x g c :=
  𝔟.proj_map_z_equiv_invariance hg c hg (one_smul K _).symm c' 0 (by simpa using hz) (by simpa using hz')

omit hg in
theorem gl_equivariance [DecidableEq K] (γ : GL (Fin 2) K) (s : OnePoint K) (c : pair_with_step_bound M) :
    (𝔟.F_gl_action_compat γ).proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations s) c = 𝔟.proj_map_x (one_point_to_matrix_matrix_step_filtration_foundations (γ • s)) c := by
  have det : (one_point_to_matrix_matrix_step_filtration_foundations (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (det_ne_zero_2 _) γ.det_ne_zero
  obtain ⟨u, -, hu⟩ := gl_action_preserves_one_point_rep γ s
  have zero := (one_point_orthogonality_iff_eq (γ • s) (γ • s)).2 rfl
  have existence_nonzero_denominator : (one_point_to_matrix_matrix_step_filtration_foundations (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 0 * (embed_pair_at_index s).1 +
      (one_point_to_matrix_matrix_step_filtration_foundations (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 1 * (embed_pair_at_index s).2 = 0 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h₁ := congrArg Prod.fst hu
    have h₂ := congrArg Prod.snd hu
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
    linear_combination one_point_to_matrix_matrix_step_filtration_foundations (γ • s) 0 0 * h₁ + one_point_to_matrix_matrix_step_filtration_foundations (γ • s) 0 1 * h₂ + u * zero
  obtain ⟨a, ha⟩ : ∃ a : K, (one_point_to_matrix_matrix_step_filtration_foundations (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K)) 0 = a • one_point_to_matrix_matrix_step_filtration_foundations s 0 := by
    generalize one_point_to_matrix_matrix_step_filtration_foundations (γ • s) * (γ : Matrix (Fin 2) (Fin 2) K) = t at existence_nonzero_denominator
    cases s with
    | infty => exact ⟨t 0 1, funext (Fin.forall_fin_two.2 ⟨by simpa [embed_pair_at_index, one_point_to_matrix_matrix_step_filtration_foundations] using existence_nonzero_denominator, by simp [one_point_to_matrix_matrix_step_filtration_foundations]⟩)⟩
    | coe b =>
      refine ⟨t 0 0, funext (Fin.forall_fin_two.2 ⟨by simp [one_point_to_matrix_matrix_step_filtration_foundations], ?_⟩)⟩
      simpa [embed_pair_at_index, one_point_to_matrix_matrix_step_filtration_foundations] using eq_neg_of_add_eq_zero_right existence_nonzero_denominator
  rw [← 𝔟.gl_equivariance (det_ne_zero_2 _) c γ]
  exact ((𝔟.F_gl_action_compat γ).proj_map_z_equiv_invariance (det_ne_zero_2 s) c det ha c 0 (by simp) (by simp)).symm

end matrix_step_filtration_foundations.monotone_retraction_generator
end entropy_decomposition_determinant
