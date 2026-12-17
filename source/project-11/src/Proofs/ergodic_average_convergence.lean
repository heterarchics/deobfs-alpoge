module

public import Proofs.step_function_energy_density
import Proofs.shift_step_measure

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

section padic_matrix_height_bounds
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 approx_extension : integral_element_structure M) (c c' : step_function_structure_matrix_step_filtration_foundations M)
theorem iterate_add_comm (z z' : M.F) (q : ℕ) : truncate_sequence_matrix_step_filtration_foundations (z ⊞₂ z') q = truncate_sequence_matrix_step_filtration_foundations z q ⊞₂ pi_submodule fun _ => z' := by
  simp only [truncate_sequence_matrix_step_filtration_foundations, pi_submodule_add, step_function_structure_entropy_decomposition_determinant.shift_join_commute]
theorem iterate_dist_sq_scaling (z z' : M.F) (q : ℕ) : dist (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [dist_scaled_element, mul_pow, Real.sq_sqrt q.cast_nonneg]
theorem iterate_convex_combo (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    truncate_sequence_matrix_step_filtration_foundations (is_isometric_embedding_convex_comb z z' t) q = is_isometric_embedding_convex_comb (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) t := by
  simp only [truncate_sequence_matrix_step_filtration_foundations, pointwise_interpolation_commutes _ _ ht, isometry_preserves_geodesic_convex_geometry_busemann (step_function_structure_entropy_decomposition_determinant.translation_is_isometry _) z z' ht]
theorem step_function_structure_matrix_step_filtration_foundations.normalize_well_defined {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.support_pair p).C_measure_equals = (c.support_pair p').C_measure_equals :=
  step_function_structure_entropy_decomposition_determinant.unique_by_step _ fun a => (step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step _ a).trans (((c.step a).pointwise_equals_global_limit hp').trans ((c.step a).pointwise_equals_global_limit hp).symm)
theorem step_function_structure_matrix_step_filtration_foundations.density_nonneg_filtration_winding_number_lattice : 0 ≤ c.sup_value := integral_nonneg fun a => (c.step a).density_nonneg_filtration_winding_number_lattice
include hg
theorem integral_element_structure.ergodic_avg_limit_c (z : M.F) : Tendsto (fun q : ℕ => (inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (step_function_structure_entropy_decomposition_determinant.ite_one_zero (𝔟.truncation_submodule g q)) -
    inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (step_function_structure_entropy_decomposition_determinant.ite_one_zero (𝔟.truncation_submodule g q))) / q) atTop (𝓝 (𝔟.lipschitz_extension g z)) := 𝔟.winding_number_converges hg z
theorem step_function_structure_matrix_step_filtration_foundations.ergodic_avg_limit_c (z : M.F) : Tendsto (fun q : ℕ => (inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (c.truncation_submodule g hg q) -
    inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (c.truncation_submodule g hg q)) / q) atTop (𝓝 (c.lipschitz_extension g z)) := by
  simpa only [(c.winding_number_integral_from_zero hg z _).2, integral_div] using c.curve_measure_tendsto_integral hg z
theorem integral_element_structure.ergodic_avg_eq_finite_c {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) : 𝔟.lipschitz_extension g z = 𝔟.local_energy_density g z R :=
  𝔟.measure_eq_finite_approximation hg hz
theorem step_function_structure_matrix_step_filtration_foundations.ergodic_avg_eq_finite_c {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) : c.lipschitz_extension g z = c.local_energy_density g z R := by
  simp only [step_function_structure_matrix_step_filtration_foundations.lipschitz_extension, step_function_structure_matrix_step_filtration_foundations.local_energy_density, integral_element_structure.ergodic_avg_eq_finite_c hg _ hz]
theorem integral_element_structure.ergodic_avg_integral_rep (z : M.F) :
    𝔟.lipschitz_extension g z = ∫ θ in (0 : ℝ)..1, 𝔟.lipschitz_extension g ((z.bounded_shift θ).quantize_step 1 0 one_pos) := 𝔟.measure_integral_formula hg z
theorem integral_element_structure.ergodic_avg_zero : 𝔟.lipschitz_extension g 0 = 0 := 𝔟.measure_zero_is_zero hg
theorem integral_element_structure.ergodic_avg_shift_linear (z : M.F) (a : ℝ) : 𝔟.lipschitz_extension g (z.bounded_shift a) = 𝔟.lipschitz_extension g z + a * 𝔟.rank_in_subset :=
  𝔟.char_additive_shift_implies_constant_shift hg hg (𝔟.step_shift_additive_filtration_winding_number_lattice hg z a)
theorem integral_element_structure.const_ergodic_avg_eval (S : M.Sub Unit) (z : M.F) : (integral_element_structure.const S).lipschitz_extension g z = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) z := by
  have := (integral_element_structure.const S).char_additive_shift_implies_constant_shift hg hg (z := 0) (z' := z) (m := inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero S) z) fun q => by
    rw [integral_element_structure.of_constant_sub hg, integral_element_structure.winding_number_zero, zero_add]
  rwa [integral_element_structure.ergodic_avg_zero hg, zero_add] at this
theorem integral_element_structure.ergodic_avg_monotone {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.lipschitz_extension g z ≤ 𝔟.lipschitz_extension g z' :=
  𝔟.measure_monotone_in_step hg h
theorem integral_element_structure.ergodic_avg_difference_monotone (h_basis_le : approx_extension ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.lipschitz_extension g z - approx_extension.lipschitz_extension g z ≤ 𝔟.lipschitz_extension g z' - approx_extension.lipschitz_extension g z' := by
  have := le_of_tendsto_of_tendsto' ((approx_extension.winding_number_converges hg z').sub (approx_extension.winding_number_converges hg z))
    ((𝔟.winding_number_converges hg z').sub (𝔟.winding_number_converges hg z)) fun q => by
      simpa only [← sub_div] using div_le_div_of_nonneg_right (𝔟.difference_bound_filtration_winding_number_lattice approx_extension h_basis_le h q) q.cast_nonneg
  linarith
theorem integral_element_structure.ergodic_avg_column_scale_inv {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.lipschitz_extension g' z = 𝔟.lipschitz_extension g z := by
  simpa using 𝔟.char_additive_shift_implies_constant_shift hg hg' (m := 0) fun q => by rw [𝔟.invariant_under_row_scaling hg hg' h, zero_mul, add_zero]
theorem integral_element_structure.step_top_bot_reduction {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.lipschitz_extension g z = inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (𝔟.support_pair (matrix_to_pair g))) z := by
  have rk : finite_strict_complete_distance.log_cubed_bound (𝔟.support_pair (matrix_to_pair g)) = 𝔟.rank_in_subset := 𝔟.pointwise_equals_global_limit fun h => hg (by
    rw [matrix_to_pair, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have shift_variable_poly := 𝔟.measure_step_boundary_formula hg (z := z.bounded_shift (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.ergodic_avg_shift_linear hg, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, finite_strict_complete_distance.val_unfold, rk] at shift_variable_poly
  exact add_right_cancel shift_variable_poly
set_option linter.unusedSectionVars false in
theorem integral_element_structure.scalar_twist_shifts (γ : GL (Fin 2) K) (z : M.F) : (𝔟.F_gl_action_compat γ).lipschitz_extension (g * γ) z = 𝔟.lipschitz_extension g z := by
  simp only [integral_element_structure.lipschitz_extension, integral_element_structure.gl_action_lattice_eq]
theorem integral_element_structure.eval_invariant_under_hom {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (z : M.F) :
    (𝔟.hom φ).lipschitz_extension g (finite_strict_complete_distance.cone_maps_to_cone φ hφ z) = 𝔟.lipschitz_extension g z := by
  simpa using 𝔟.char_additive_shift_implies_constant_shift hg hg (m := 0) fun q => by rw [𝔟.invariant_under_homomorphism φ hφ, zero_mul, add_zero]
omit hg in
theorem integral_element_structure.bessel_pull_scaling (Λ : chain_threshold_structure K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).lipschitz_extension (one_point_to_matrix_matrix_step_filtration_foundations s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.lipschitz_extension (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) z := by
  have det : ∀ v : OnePoint K, (one_point_to_matrix_matrix_step_filtration_foundations v).det ≠ 0 := fun v => by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_2]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).winding_number_converges (det s) _).comp (tendsto_id.const_mul_atTop' Λ.q_pos))
    (((𝔟.winding_number_converges (det _) z).const_mul _).congr fun m => ?_)
  rw [Function.comp_apply, id, 𝔟.pull_scaling_formula, Nat.cast_mul, mul_div_mul_left _ _ hq, mul_div_assoc]
end padic_matrix_height_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
