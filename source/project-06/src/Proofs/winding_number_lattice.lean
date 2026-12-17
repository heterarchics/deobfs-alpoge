module

public import Proofs.scaled_element_support
public import Proofs.triangular_matrix_invariants

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem pointwise_interpolation_commutes {J : Type} [Fintype J] (x y : J → M.F) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    is_isometric_embedding_convex_comb (pi_submodule x) (pi_submodule y) t = pi_submodule fun j => is_isometric_embedding_convex_comb (x j) (y j) t := by
  simp only [convex_combo_eq_nnnreal_smul _ _ ht, pi_submodule_smul, pi_submodule_add]

theorem step_shift_commutes_with (z : M.F) (a : ℝ) (q : ℕ) : truncate_sequence_matrix_step_filtration_foundations (z.is_unit_translation a) q = (truncate_sequence_matrix_step_filtration_foundations z q).is_unit_translation a := by
  ext1
  funext b
  simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_of_scaled_element, sub_right_comm]

namespace integral_element_structure
variable (𝔟 approx_extension : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K}

theorem step_shift_additive_filtration_winding_number_lattice (hg : g.det ≠ 0) (z : M.F) (a : ℝ) (q : ℕ) :
    𝔟.winding_number_def g (z.is_unit_translation a) q = 𝔟.winding_number_def g z q + a * 𝔟.rank_in_subset * q := by
  rw [winding_number_def, winding_number_def, step_shift_commutes_with, step_function_structure_entropy_decomposition_determinant.pairing_add_const_right, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, finite_strict_complete_distance.val_unfold, 𝔟.basis_map_formula hg]
  ring

theorem of_constant_sub (hg : g.det ≠ 0) (S : M.Sub Unit) (z : M.F) (q : ℕ) :
    (const S).winding_number_def g z q = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule S) z * q := by
  rw [winding_number_def, const_theta_identity S hg, support_embedding_commute, truncate_sequence_matrix_step_filtration_foundations, truncate_sequence_matrix_step_filtration_foundations, pi_submodule_dist_eq_sum, pi_submodule_dist_eq_sum, ← Finset.sum_sub_distrib]
  simp [step_function_structure_entropy_decomposition_determinant.pairing_add_const_right, dist_symm_normed_cone_structure z, mul_comm]

theorem monotone_in_step_filtration_winding_number_lattice_2 (q : ℕ) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (a : ℝ) :
    𝔟.integrand_def g q z a ≤ 𝔟.integrand_def g q z' a :=
  finite_strict_complete_distance.val_strictMono_x.monotone (inf_le_inf_left _ (pi_submodule_mono fun _ => h _))

theorem monotone_in_step_filtration_winding_number_lattice_3 {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) : 𝔟.winding_number_def g z q ≤ 𝔟.winding_number_def g z' q := by
  rw [← sub_nonneg, winding_number_integral_formula]
  exact integral_nonneg fun a => sub_nonneg.2 (𝔟.monotone_in_step_filtration_winding_number_lattice_2 q h a)

theorem difference_bound_filtration_winding_number_lattice (h_basis_le : approx_extension ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (q : ℕ) :
    approx_extension.winding_number_def g z' q - approx_extension.winding_number_def g z q ≤ 𝔟.winding_number_def g z' q - 𝔟.winding_number_def g z q := by
  rw [winding_number_integral_formula, winding_number_integral_formula]
  refine integral_mono (approx_extension.integrand_difference_integrable g q z' z) (𝔟.integrand_difference_integrable g q z' z) fun a => ?_
  have le := valued_lattice.rel_mono_left_modular_lattice_metric_2 (inf_le_inf_left (𝔟.truncation_submodule g q) ((pi_submodule_mono fun _ => h _ :
    (truncate_sequence_matrix_step_filtration_foundations z q).step a ≤ (truncate_sequence_matrix_step_filtration_foundations z' q).step a))) (approx_extension.truncation_submodule g q)
  simp only [valued_lattice.rel, inf_right_comm _ _ (approx_extension.truncation_submodule g q), inf_eq_right.2 (lattice_monotone_in_bound h_basis_le g q)] at le
  exact sub_le_sub_iff.2 ((add_comm _ _).trans_le (sub_le_sub_iff.1 le))

theorem invariant_under_row_scaling {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) {a : K}
    (h : g' 0 = a • g 0) (z : M.F) (q : ℕ) : 𝔟.winding_number_def g' z q = 𝔟.winding_number_def g z q := by
  have step : ∀ (y : M.F) b, 𝔟.integrand_def g' q y b = 𝔟.integrand_def g q y b := fun y b =>
    𝔟.b_invariant_row_scaling_eq hg hg' h q fun i j hij => y.anti (sub_le_sub_left (Nat.cast_le.2 hij) b)
  simp only [winding_number_integral_from_zero, step]

theorem invariant_under_homomorphism {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (z : M.F) (q : ℕ) :
    (𝔟.hom φ).winding_number_def g (finite_strict_complete_distance.cone_maps_to_cone φ hφ z) q = 𝔟.winding_number_def g z q := by
  have step : ∀ (y : M.F) b, (𝔟.hom φ).integrand_def g q (finite_strict_complete_distance.cone_maps_to_cone φ hφ y) b = 𝔟.integrand_def g q y b := fun y b =>
    𝔟.b_invariant_hom_invariant φ hφ g q fun i => y.step (b - i)
  have zero : (0 : N.F) = finite_strict_complete_distance.cone_maps_to_cone φ hφ 0 := (step_function_structure_entropy_decomposition_determinant.map_const_is_const _ _ _ 0).symm
  simp only [winding_number_integral_from_zero, zero, step]

theorem pull_decomposition_filtration_winding_number_lattice_2 (Λ : chain_threshold_structure K) (s : OnePoint K) (m : ℕ) (z : M.F) (a : ℝ) :
    (𝔟.pull Λ).integrand_def (one_point_to_matrix_matrix_step_filtration_foundations s) (Λ.q * m) ((Λ.q : ℝ≥0) • z) a =
      ∑ r : Fin Λ.q, 𝔟.integrand_def (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) m z ((a - (r : ℕ)) / Λ.q) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  rw [integrand_def, b_invariant_pull_decomposition]
  refine Finset.sum_congr rfl fun r _ => congrArg _ (funext fun j => ?_)
  rw [step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div (by exact_mod_cast Λ.q_pos.ne')]
  congr 1
  push_cast
  field_simp
  ring

theorem pull_scaling_formula (Λ : chain_threshold_structure K) (s : OnePoint K) (m : ℕ) (z : M.F) :
    (𝔟.pull Λ).winding_number_def (one_point_to_matrix_matrix_step_filtration_foundations s) ((Λ.q : ℝ≥0) • z) (Λ.q * m) =
      Λ.q * (Λ.q * 𝔟.winding_number_def (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) z m) := by
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  have int := 𝔟.integrand_difference_integrable (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) m z 0
  rw [winding_number_integral_from_zero, ← normed_smul_metric_space.norm_smul_zero (X := M.F) (Λ.q : ℝ≥0)]
  simp only [pull_decomposition_filtration_winding_number_lattice_2, ← Finset.sum_sub_distrib]
  rw [integral_finsetSum _ fun (r : Fin Λ.q) _ => (int.comp_div hq).comp_sub_right (r : ℕ),
    Finset.sum_congr rfl fun (r : Fin Λ.q) _ => (integral_sub_right_eq_self (fun a =>
      𝔟.integrand_def (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) m z (a / Λ.q) - 𝔟.integrand_def (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) m 0 (a / Λ.q)) (r : ℕ)),
    Measure.integral_comp_div fun a => 𝔟.integrand_def (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) m z a - 𝔟.integrand_def (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) m 0 a,
    ← winding_number_integral_from_zero]
  simp

theorem char_additive_shift_implies_constant_shift {N : finite_strict_complete_distance.{0} K} {𝔠 : integral_element_structure N} {g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (hg' : g'.det ≠ 0) {z : M.F} {z' : N.F} {m : ℝ} (h : ∀ q, 𝔠.winding_number_def g' z' q = 𝔟.winding_number_def g z q + m * q) :
    𝔠.congruence_bound g' z' = 𝔟.congruence_bound g z + m := by
  refine tendsto_nhds_unique (𝔠.winding_number_converges hg' z') (((𝔟.winding_number_converges hg z).add_const m).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with q hq
  rw [h, add_div, mul_div_cancel_right₀ _ (by positivity)]

theorem bound_le_dimension : 𝔟.rank_in_subset ≤ M.top_val := by
  rw [← 𝔟.pointwise_equals_global_limit (p := (1, 0)) (by simp)]
  exact finite_strict_complete_distance.val_strictMono_x.monotone le_top

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
