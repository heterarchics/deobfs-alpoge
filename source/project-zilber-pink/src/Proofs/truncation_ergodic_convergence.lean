module
public import Proofs.step_function_subunit
import Proofs.shifted_step_function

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
theorem trunc_additivity (z z' : M.F) (q : ℕ) : truncate_sequence_matrix_step_filtration_foundations (z ⊞₂ z') q = truncate_sequence_matrix_step_filtration_foundations z q ⊞₂ pi_submodule fun _ => z' := by
  rw [truncate_sequence_matrix_step_filtration_foundations, truncate_sequence_matrix_step_filtration_foundations, pi_map_add]; simp only [step_function_structure_entropy_decomposition_determinant.shift_convolution_commute]
theorem trunc_distance_scaling (z z' : M.F) (q : ℕ) : dist (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) ^ 2 = q * dist z z' ^ 2 := by
  rw [step_distance_scaling, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
theorem trunc_convex_compatibility (z z' : M.F) (q : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    truncate_sequence_matrix_step_filtration_foundations (to_transfer_data z z' t) q = to_transfer_data (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) t := by
  rw [truncate_sequence_matrix_step_filtration_foundations, truncate_sequence_matrix_step_filtration_foundations, truncate_sequence_matrix_step_filtration_foundations, convex_combination_commutes _ _ ht]; congr 1; funext i
  exact geodesic_commutes_with_isometry (step_function_structure_entropy_decomposition_determinant.translation_is_isometry ((i : ℕ) : ℝ)) z z' ht
theorem step_function_structure_matrix_step_filtration_foundations.direction_well_defined {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.box_sum_over_finite_set p).measure_m_equals_opaque_constant = (c.box_sum_over_finite_set p').measure_m_equals_opaque_constant := by
  refine step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness _ fun a => ?_
  rw [step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step]
  show finite_strict_complete_distance.theta_log_map ((c.step a).box_sum_over_finite_set p') = finite_strict_complete_distance.theta_log_map ((c.step a).box_sum_over_finite_set p)
  rw [integral_element_structure.norm_of_eq_step_size _ hp', integral_element_structure.norm_of_eq_step_size _ hp]
theorem step_function_structure_matrix_step_filtration_foundations.digit_extraction_is_nonnegative : 0 ≤ c.digit_weighted_with_piecewise_gamma := integral_nonneg fun a => (c.step a).digit_extraction_is_nonnegative
include hg
theorem integral_element_structure.evaluation_tendsto (z : M.F) : Tendsto (fun q : ℕ => (fin_sum_inclusion (truncate_sequence_matrix_step_filtration_foundations z q) (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.cons_vector g q)) -
    fin_sum_inclusion (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.cons_vector g q))) / q) atTop (𝓝 (𝔟.derivation_image g z)) := 𝔟.bezout_tendsto_limit hg z
theorem step_function_structure_matrix_step_filtration_foundations.evaluation_tendsto (z : M.F) : Tendsto (fun q : ℕ => (fin_sum_inclusion (truncate_sequence_matrix_step_filtration_foundations z q) (c.cons_vector g hg q) -
    fin_sum_inclusion (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (c.cons_vector g hg q)) / q) atTop (𝓝 (c.derivation_image g z)) :=
  (c.tendsto_scaled_integral_convergence hg z).congr fun q => by rw [integral_div, ← (c.integral_difference_formula hg z q).2]
theorem integral_element_structure.c_trunc_eq_c_finite {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) : 𝔟.derivation_image g z = 𝔟.local_energy_density g z R := 𝔟.b_eq_b_under hg hz
theorem step_function_structure_matrix_step_filtration_foundations.c_trunc_eq_c_finite {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) : c.derivation_image g z = c.local_energy_density g z R := by
  unfold step_function_structure_matrix_step_filtration_foundations.derivation_image step_function_structure_matrix_step_filtration_foundations.local_energy_density; congr 1; funext a; rw [(c.step a).b_eq_b_under hg hz]
theorem integral_element_structure.ergodic_avg_integral_rep (z : M.F) :
    𝔟.derivation_image g z = ∫ θ in (0 : ℝ)..1, 𝔟.derivation_image g ((z.translate_step θ).quantize_step 1 0 one_pos) := 𝔟.integral_path_average_formula hg z
theorem integral_element_structure.ergodic_avg_zero : 𝔟.derivation_image g 0 = 0 := 𝔟.b_zero hg
theorem integral_element_structure.beta_shift_additive (z : M.F) (a : ℝ) : 𝔟.derivation_image g (z.translate_step a) = 𝔟.derivation_image g z + a * 𝔟.rank_in_subset :=
  𝔟.chart_offset_additive hg hg (m := a * 𝔟.rank_in_subset) fun q => by rw [𝔟.shift_additivity_of hg]
theorem integral_element_structure.beta_const_eq_eval (S : M.Sub Unit) (z : M.F) : (integral_element_structure.const S).derivation_image g z = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) z := by
  simpa [integral_element_structure.b_zero _ hg] using integral_element_structure.chart_offset_additive (integral_element_structure.const S) (𝔠 := integral_element_structure.const S) hg hg (z := 0) (z' := z)
    (m := fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv S) z) fun q => by rw [integral_element_structure.constant_sub_formula hg, integral_element_structure.winding_number_zero, zero_add]
theorem integral_element_structure.beta_monotone_in_step {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.derivation_image g z ≤ 𝔟.derivation_image g z' := 𝔟.measure_monotone_in_step hg h
theorem integral_element_structure.beta_difference_monotone (h_basis_le : approx_extension ≤ 𝔟) {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) :
    𝔟.derivation_image g z - approx_extension.derivation_image g z ≤ 𝔟.derivation_image g z' - approx_extension.derivation_image g z' := by
  have t := fun (𝔞 : integral_element_structure M) (y : M.F) => 𝔞.bezout_tendsto_limit hg y
  refine le_of_tendsto_of_tendsto' ((t 𝔟 z).sub (t approx_extension z)) ((t 𝔟 z').sub (t approx_extension z')) fun q => ?_
  rw [← sub_div, ← sub_div]
  exact div_le_div_of_nonneg_right (by linarith [integral_element_structure.monotone_difference 𝔟 approx_extension (g := g) h_basis_le h q]) q.cast_nonneg
theorem integral_element_structure.beta_invariant_under_column_scaling {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (z : M.F) :
    𝔟.derivation_image g' z = 𝔟.derivation_image g z := by
  simpa using 𝔟.chart_offset_additive hg hg' (m := 0) fun q => by simp [𝔟.column_scaling_invariance hg hg' h z q]
theorem integral_element_structure.beta_step_support_formula {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.derivation_image g z = fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (𝔟.box_sum_over_finite_set (matrix_to_pair g))) z := by
  have hp : matrix_to_pair g ≠ 0 := fun h => hg (by
    simp only [matrix_to_pair, Prod.mk_eq_zero, neg_eq_zero] at h; rw [Matrix.det_fin_two, h.1, h.2]; ring)
  obtain ⟨y, rfl⟩ : ∃ y : M.F, z = y.translate_step a :=
    ⟨z.translate_step (-a), by rw [step_function_structure_entropy_decomposition_determinant.step_add_compose, neg_add_cancel, step_function_structure_entropy_decomposition_determinant.step_zero_eq_self]⟩
  simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_self] at h₀ h₁
  rw [integral_element_structure.beta_shift_additive hg 𝔟, 𝔟.integral_step_function_identity hg (fun b hb => top_unique (h₀.symm.le.trans (y.anti hb)))
    (fun b hb => by simpa using h₁ (b + a) (by linarith)), step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val]
  show _ = _ + a * finite_strict_complete_distance.theta_log_map (𝔟.box_sum_over_finite_set (matrix_to_pair g)); rw [integral_element_structure.norm_of_eq_step_size _ hp]
set_option linter.unusedSectionVars false in
theorem integral_element_structure.gamma_equiv_transform (γ : GL (Fin 2) K) (z : M.F) : (𝔟.gamma_order_equiv γ).derivation_image (g * γ) z = 𝔟.derivation_image g z := by
  simp only [integral_element_structure.derivation_image, integral_element_structure.gl_action_right_mul_invariance]
theorem integral_element_structure.beta_homomorphism_invariance {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.theta_log_map (M := N) (φ.app Unit A) = finite_strict_complete_distance.theta_log_map A) (z : M.F) :
    (𝔟.hom φ).derivation_image g (finite_strict_complete_distance.lift_filter_from_submodule φ hφ z) = 𝔟.derivation_image g z := by
  simpa using 𝔟.chart_offset_additive (𝔠 := 𝔟.hom φ) hg hg (m := 0) fun q => by simp [𝔟.homomorphism_invariance φ hφ z q]
omit hg in
theorem integral_element_structure.beta_pull_scaling (Λ : chain_threshold_structure K) (s : OnePoint K) (z : M.F) :
    (𝔟.pull Λ).derivation_image (one_point_matrix_matrix_step_filtration_foundations s) ((Λ.q : ℝ≥0) • z) = Λ.q * 𝔟.derivation_image (one_point_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) z := by
  have hd : ∀ t : OnePoint K, (one_point_matrix_matrix_step_filtration_foundations t).det ≠ 0 := fun t => by rw [one_point_matrix_det_one_matrix_step_filtration_foundations_3]; exact one_ne_zero
  have hq : (Λ.q : ℝ) ≠ 0 := by exact_mod_cast Λ.q_pos.ne'
  refine tendsto_nhds_unique (((𝔟.pull Λ).bezout_tendsto_limit (hd s) ((Λ.q : ℝ≥0) • z)).comp
    (tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_left m Λ.q_pos) tendsto_id))
    (((𝔟.bezout_tendsto_limit (hd (Λ.up 1 s)) z).const_mul (Λ.q : ℝ)).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with m hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [Function.comp_def, integral_element_structure.pull_scaling]
  push_cast
  field_simp
end padic_matrix_height_bounds
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
