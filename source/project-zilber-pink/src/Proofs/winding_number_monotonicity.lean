module
public import Proofs.step_filtration_foundations
public import Proofs.matrix_step_filtration

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem sub_modular_inequality {ι : Type} [Fintype ι] {J J' X X' : M.Sub ι} (left_kernel_of_one_minus_eps : J' ≤ J) (hX : X ≤ X') :
    finite_strict_complete_distance.theta_log_map (J' ⊓ X') - finite_strict_complete_distance.theta_log_map (J' ⊓ X) ≤ finite_strict_complete_distance.theta_log_map (J ⊓ X') - finite_strict_complete_distance.theta_log_map (J ⊓ X) := by
  have hm := finite_strict_complete_distance.rank_modular_law_matroid_filtration_valuation (J ⊓ X) (J' ⊓ X')
  rw [inf_inf_inf_comm, inf_eq_right.2 left_kernel_of_one_minus_eps, inf_eq_left.2 hX] at hm
  linarith [finite_strict_complete_distance.val_strictMono_x.monotone (sup_le (inf_le_inf_left J hX) (inf_le_inf_right X' left_kernel_of_one_minus_eps))]

theorem convex_combination_commutes {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    to_transfer_data (pi_submodule x) (pi_submodule y) t = pi_submodule fun j => to_transfer_data (x j) (y j) t := by
  have hD (u v : J → M.F) : dist (pi_submodule u) (pi_submodule v) = √(∑ j, dist (u j) (v j) ^ 2) := by
    rw [← pi_map_dist_sq_eq_sum, Real.sqrt_sq dist_nonneg]
  refine (geodesic_uniqueness ht (le_of_eq ?_) (le_of_eq ?_)).symm <;>
    simp only [hD, geodesic_distance_property _ _ ht, geodesic_dist_to_endpoint _ _ ht, mul_pow, ← Finset.mul_sum,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht.1, Real.sqrt_sq (sub_nonneg.2 ht.2)]

theorem commutes_with_polynomial_basis_filtration_scaling (z : M.F) (a : ℝ) (q : ℕ) : truncate_sequence_matrix_step_filtration_foundations (z.translate_step a) q = (truncate_sequence_matrix_step_filtration_foundations z q).translate_step a :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun b => by simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_shift, sub_right_comm])

namespace integral_element_structure
variable (𝔟 approx_extension : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K}

theorem shift_additivity_of (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.winding_number_def g (z.translate_step a) q = 𝔟.winding_number_def g z q + a * 𝔟.rank_in_subset * q := by
  simp only [winding_number_def, commutes_with_polynomial_basis_filtration_scaling, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, finite_strict_complete_distance.val_unfold, 𝔟.degree_of_group_action hg]
  ring

theorem constant_sub_formula (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).winding_number_def g z q = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) z * q := by
  simp [winding_number_def, integral_element_structure.const_theta_identity S hg, subgroup_embedding_commutes, truncate_sequence_matrix_step_filtration_foundations, pi_map_norm_sq_eq_sum, ← Finset.sum_sub_distrib, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity,
    hermitian_trace_form_symmetric z]
  ring

theorem monotone_in_step_filtration_winding_number_lattice_2 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.integrand_def g q z a ≤ 𝔟.integrand_def g q z' a :=
  finite_strict_complete_distance.val_strictMono_x.monotone (inf_le_inf_left _ (pi_map_mono fun _ => h _))

theorem monotone_in_step_filtration_winding_number_lattice_3 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.winding_number_def g z q ≤ 𝔟.winding_number_def g z' q := by
  rw [← sub_nonneg, bezout_diff_as_integral]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.monotone_in_step_filtration_winding_number_lattice_2 q h a)

theorem monotone_difference (h_basis_le : approx_extension ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    approx_extension.winding_number_def g z' q - approx_extension.winding_number_def g z q ≤ 𝔟.winding_number_def g z' q - 𝔟.winding_number_def g z q := by
  rw [bezout_diff_as_integral, bezout_diff_as_integral]
  exact integral_mono (integrable_bezout_difference ..) (integrable_bezout_difference ..) fun a =>
    sub_modular_inequality (integral_element_structure.monotone_in_lattice_order h_basis_le g q) (pi_map_mono fun _ => h _)

theorem column_scaling_invariance {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.winding_number_def g' z q = 𝔟.winding_number_def g z q := by
  have hX (w : M.F) (b : ℝ) : Monotone fun i : ℕ => w.step (b - i) := fun i j hij =>
    w.anti (by gcongr)
  simp only [integral_difference_formula, integrand_def, 𝔟.height_eq_column_scaling hg hg' h q (hX _ _)]

theorem homomorphism_invariance {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).winding_number_def g (finite_strict_complete_distance.lift_filter_from_submodule φ hφ z) q = 𝔟.winding_number_def g z q := by
  rw [← sub_zero ((𝔟.hom φ).winding_number_def g _ q), ← (𝔟.hom φ).winding_number_zero g q, ← finite_strict_complete_distance.map_preserves_zero_matroid_filtration_valuation φ hφ,
    bezout_diff_as_integral, integral_difference_formula]
  congr 1 with b
  exact congrArg₂ _ (𝔟.hom_preserves_matrix_operation φ hφ g q _) (𝔟.hom_preserves_matrix_operation φ hφ g q _)

theorem pull_decomposition_filtration_winding_number_lattice_3 (Λ : chain_threshold_structure K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).integrand_def (one_point_matrix_matrix_step_filtration_foundations s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.integrand_def (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  simp only [integrand_def, 𝔟.pull_matrix_decomposition Λ s m, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply (mod_cast hq : (Λ.q : ℝ≥0) ≠ 0)]
  congr! 4 with r j
  push_cast
  field_simp
  ring

theorem pull_scaling (Λ : chain_threshold_structure K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).winding_number_def (one_point_matrix_matrix_step_filtration_foundations s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.winding_number_def (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) z m) := by
  set g' := one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s)
  set F : ℝ → ℝ := fun b => 𝔟.integrand_def g' m z b - 𝔟.integrand_def g' m 0 b
  have hq : (0 : ℝ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hF : Integrable F := 𝔟.integrable_bezout_difference g' m z 0
  have key : ∀ a, (𝔟.pull Λ).integrand_def (one_point_matrix_matrix_step_filtration_foundations s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a -
      (𝔟.pull Λ).integrand_def (one_point_matrix_matrix_step_filtration_foundations s) (Λ.q * m) 0 a = ∑ r : Fin Λ.q, F ((a - (r : ℕ)) / Λ.q) := fun a => by
    simpa [F, normed_smul_metric_space.smul_zero_eq_zero_normed_cone_structure_3] using congrArg₂ (· - ·) (𝔟.pull_decomposition_filtration_winding_number_lattice_3 Λ s m z a) (𝔟.pull_decomposition_filtration_winding_number_lattice_3 Λ s m 0 a)
  have hr : ∀ r : ℝ, ∫ a, F ((a - r) / Λ.q) = Λ.q * ∫ b, F b := fun r => by
    rw [integral_sub_right_eq_self (fun a => F (a / Λ.q)) r, Measure.integral_comp_div F, abs_of_pos hq,
      smul_eq_mul]
  rw [integral_difference_formula, integral_difference_formula]
  simp_rw [key]
  rw [integral_finsetSum _ fun r _ => (hF.comp_div hq.ne').comp_sub_right _]
  simp [hr, F]

theorem chart_offset_additive {N : finite_strict_complete_distance.{0} K} {𝔠 : integral_element_structure N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.winding_number_def g' z' q = 𝔟.winding_number_def g z q + m * q) :
    𝔠.derivation_image g' z' = 𝔟.derivation_image g z + m := by
  refine tendsto_nhds_unique (𝔠.bezout_tendsto_limit hg' z') (((𝔟.bezout_tendsto_limit hg z).add_const m).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with q hq
  rw [h q, add_div, mul_div_cancel_right₀ _ (mod_cast hq)]

theorem b_bound_le_m_bound : 𝔟.rank_in_subset ≤ M.lift_sum_formula := by
  simpa [finite_strict_complete_distance.rank_top_formula, 𝔟.degree_of_group_action (g := (1 : Matrix (Fin 2) (Fin 2) K)) (by simp)] using
    finite_strict_complete_distance.val_strictMono_x.monotone (le_top : 𝔟.cons_vector 1 1 ≤ ⊤)

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
