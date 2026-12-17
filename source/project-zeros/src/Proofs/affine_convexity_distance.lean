module

public import Proofs.floor_shift_function
import Proofs.lattice_discriminant_bounds
import Proofs.winding_number_monotonicity
import Proofs.joint_measure_shifts
import Proofs.lattice_valuation_measure
import Proofs.clamp_quantization_l1
import Proofs.sup_convolution_approximation
import Proofs.normed_cone_structure

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 entropy_decomposition_determinant.matrix_step_filtration_foundations Matrix Polynomial normed_smul_metric_space
open scoped NNReal

theorem affine_map_convexity (t : ℝ≥0) (s : ℝ) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a : ℝ => (t : ℝ) * a + s := by
  refine ⟨fun x y hxy => ?_, ⟨t + |s|, fun a => ?_⟩⟩
  · have : (t : ℝ) * x ≤ t * y := mul_le_mul_of_nonneg_left hxy t.2
    linarith
  · have h1 : |(t : ℝ) * a + s| ≤ t * |a| + |s| := by
      calc |(t : ℝ) * a + s| ≤ |(t : ℝ) * a| + |s| := abs_add_le _ _
        _ = t * |a| + |s| := by rw [abs_mul, NNReal.abs_eq]
    nlinarith [abs_nonneg a, abs_nonneg s, t.2, mul_nonneg (abs_nonneg s) (abs_nonneg a)]

theorem linear_map_convexity (t : ℝ≥0) : step_function_structure_entropy_decomposition_determinant.chain_threshold_structure fun a : ℝ => (t : ℝ) * a := by
  simpa using affine_map_convexity t 0

theorem comp_affine_eq_smul_add {L : Type*} [valued_complete_lattice L] (t : ℝ≥0) (s : ℝ) (x : step_function_structure_entropy_decomposition_determinant L) :
    step_function_structure_entropy_decomposition_determinant.comp (fun a => (t : ℝ) * a + s) (affine_map_convexity t s) x = (t • x).translate_step s := by
  rw [step_function_structure_entropy_decomposition_determinant.scalar_mult_as_composition t (linear_map_convexity t) x]
  apply step_function_structure_entropy_decomposition_determinant.ext
  funext a
  rw [step_function_structure_entropy_decomposition_determinant.comp_step_formula, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.comp_step_formula]
  refine iSup_congr fun y => ?_
  have e : (a ≤ (t : ℝ) * y + s) ↔ (a - s ≤ (t : ℝ) * y) := by
    constructor <;> intro h <;> linarith
  simp only [Set.mem_setOf_eq, e]

theorem midpoint_squared_distance_bound {X : Type*} [MetricSpace X] [normed_smul_metric_space X] [katet_metric_space X] (W O V : X) :
    dist W (O ⊞₂ V) ^ 2 ≤ dist W O ^ 2 + norm_from_origin V ^ 2 - 2 * (inner_product_form W V - inner_product_form O V) := by
  have h1 := normed_smul_metric_space.additive_pairing W O V
  have h2 := normed_smul_metric_space.norm_sq_expansion O V
  have e1 : inner_product_form W (O ⊞₂ V) = (norm_from_origin W ^ 2 + norm_from_origin (O ⊞₂ V) ^ 2 - dist W (O ⊞₂ V) ^ 2) / 2 := rfl
  have e2 : inner_product_form W O = (norm_from_origin W ^ 2 + norm_from_origin O ^ 2 - dist W O ^ 2) / 2 := rfl
  linarith

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K}

theorem dist_approximation_bound (hM : M.top_val = 1) (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b) (t : ℝ≥0)
    (ht : (t : ℝ) = κ⁻¹) (q : ℕ) :
    dist ((t • c.truncation_submodule g hg q).translate_step (pair_relation_def : ℝ)) (evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q) ≤ b * √(q : ℝ) := by
  rw [← comp_affine_eq_smul_add t (pair_relation_def : ℝ) (c.truncation_submodule g hg q)]
  unfold evaluated_family_in_kernel
  have hd := step_function_structure_entropy_decomposition_determinant.dist_squared_as_integral_inner_product_integral_identities (fun a => (t : ℝ) * a + pair_relation_def) (floor_shift_function κ b pair_relation_def θ) (affine_map_convexity t pair_relation_def)
    (floor_shift_property hκ b pair_relation_def θ) (c.truncation_submodule g hg q)
  have h_exponent_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have key := step_function_structure_entropy_decomposition_determinant.inner_product_integral_identities.l2_norm_bound_by_sup (μ := (c.truncation_submodule g hg q).pushforward_measure)
    (f := fun a => (t : ℝ) * a + pair_relation_def - floor_shift_function κ b pair_relation_def θ a) h_exponent_pos.le hd
    (MeasureTheory.ae_of_all _ fun a => ?_)
  · rw [step_function_structure_entropy_decomposition_determinant.marginal_total_mass, finite_strict_complete_distance.entropy_sub_fintype_card, Fintype.card_fin, hM, mul_one] at key
    exact key
  · simp only [floor_shift_function]
    set y : ℝ := a / κ + pair_relation_def + θ with hy
    have h1 := Int.floor_le (y / b)
    have h2 := Int.lt_floor_add_one (y / b)
    have e : (b : ℝ) * (y / b) = y := by field_simp
    have h_coeff_eq_5 : (b : ℝ) * ⌊y / b⌋ ≤ y := by
      have := mul_le_mul_of_nonneg_left h1 h_exponent_pos.le
      linarith
    have h2' : y - b < (b : ℝ) * ⌊y / b⌋ := by
      have := mul_lt_mul_of_pos_left h2 h_exponent_pos
      rw [mul_add, e, mul_one] at this
      linarith
    have idempotent_commutes_with_a : (t : ℝ) * a = a / κ := by rw [ht]; ring
    rw [idempotent_commutes_with_a, abs_le]
    constructor <;> linarith

theorem limit_is_lipschitz (hM : M.top_val = 1) (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    {κ : ℝ} (hκ : 0 < κ) {b pair_relation_def : ℕ} (hb : 1 ≤ b) (h_ceil_bound_13 : b ∣ 2 * pair_relation_def) {θ : ℝ} (hθ : 0 ≤ θ) (theta_shift_ne_zero : θ < b)
    (htop : ∀ x ≤ -κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊤)
    (hbot : ∀ x > κ * ((pair_relation_def : ℝ) - b), c.step x = integral_element_structure.const ⊥) {z : M.F} (hz : is_step_function_matrix_step_filtration_foundations z pair_relation_def) (a' : M.F) :
    ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧ ∀ q : ℕ, 1 ≤ q →
      dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (swap_sum_components c g hg hκ b pair_relation_def θ q) ≤
        √(q : ℝ) * (dist z a' + √(norm_from_origin a' ^ 2 + c.cofinite_limit_distance c / κ ^ 2 - 2 * c.lipschitz_extension g a' / κ) + b + ε q) := by
  set t : ℝ≥0 := ⟨κ⁻¹, (inv_pos.2 hκ).le⟩ with ht
  have pred_trace : (t : ℝ) = κ⁻¹ := rfl
  set T : ℝ := norm_from_origin a' ^ 2 + c.cofinite_limit_distance c / κ ^ 2 - 2 * c.lipschitz_extension g a' / κ with hT
  set F : ℕ → ℝ := fun q => norm_from_origin a' ^ 2 + (t : ℝ) ^ 2 * c.cofinite_limit_distance c -
    2 * (t : ℝ) * ((inner_product_form (truncate_sequence_matrix_step_filtration_foundations a' q) (c.truncation_submodule g hg q) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (c.truncation_submodule g hg q)) / q) with hF
  have h_obtain_5 : Filter.Tendsto F Filter.atTop (nhds T) := by
    have e1 : T = (norm_from_origin a' ^ 2 + (t : ℝ) ^ 2 * c.cofinite_limit_distance c) - 2 * (t : ℝ) * c.lipschitz_extension g a' := by
      rw [hT, pred_trace]; ring
    rw [e1]
    refine (((step_function_structure_matrix_step_filtration_foundations.evaluation_tendsto hg c a').const_mul (2 * (t : ℝ))).const_sub _).congr (fun q => ?_)
    simp only [hF]
  refine ⟨fun q => √(F q) - √T, ?_, fun q hq => ?_⟩
  · have h2 := ((Real.continuous_sqrt.tendsto T).comp h_obtain_5).sub_const (√T)
    rw [sub_self] at h2
    exact h2
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : norm_from_origin a' = dist a' 0 := rfl
  have d1 : dist (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (truncate_sequence_matrix_step_filtration_foundations (a'.translate_step pair_relation_def) q) = √(q : ℝ) * dist z a' := by
    rw [step_distance_scaling, step_function_structure_entropy_decomposition_determinant.dist_preserved_under_step_map]
  have d2 : dist (truncate_sequence_matrix_step_filtration_foundations (a'.translate_step pair_relation_def) q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ (t • c.truncation_submodule g hg q).translate_step (pair_relation_def : ℝ)) ≤
      √(q : ℝ) * √(F q) := by
    rw [entropy_decomposition_determinant.matrix_step_filtration_foundations.commutes_with_polynomial_basis_filtration_scaling, normed_smul_metric_space.op_commutativity (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q), step_function_structure_entropy_decomposition_determinant.shift_convolution_commute, step_function_structure_entropy_decomposition_determinant.dist_preserved_under_step_map,
      normed_smul_metric_space.op_commutativity]
    have hsq := midpoint_squared_distance_bound (truncate_sequence_matrix_step_filtration_foundations a' q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (t • c.truncation_submodule g hg q)
    rw [trunc_distance_scaling a' 0 q, normed_smul_metric_space.norm_smul_nnreal, normed_smul_metric_space.inner_smul_right_normed_cone_structure, normed_smul_metric_space.inner_smul_right_normed_cone_structure, mul_pow,
      step_function_structure_matrix_step_filtration_foundations.norm_sq_up_equals_j_times hg c q] at hsq
    have lie_basis_def : (q : ℝ) * F q = q * dist a' 0 ^ 2 + (t : ℝ) ^ 2 * (q * c.cofinite_limit_distance c) -
        2 * ((t : ℝ) * inner_product_form (truncate_sequence_matrix_step_filtration_foundations a' q) (c.truncation_submodule g hg q) - t * inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (c.truncation_submodule g hg q)) := by
      simp only [hF, hn]
      field_simp
    rw [← Real.sqrt_mul zero_character_bounded_denominator.le, ← abs_of_nonneg dist_nonneg]
    exact Real.abs_le_sqrt (by rw [lie_basis_def]; exact hsq)
  have d3 : dist (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ (t • c.truncation_submodule g hg q).translate_step (pair_relation_def : ℝ)) (swap_sum_components c g hg hκ b pair_relation_def θ q) ≤
      b * √(q : ℝ) := by
    unfold swap_sum_components
    calc _ ≤ dist (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) +
          dist ((t • c.truncation_submodule g hg q).translate_step (pair_relation_def : ℝ)) (evaluated_family_in_kernel c g hg hκ b pair_relation_def θ q) := normed_smul_metric_space.op_lipschitz _ _ _ _
      _ ≤ b * √(q : ℝ) := by
        rw [dist_self, zero_add]
        exact dist_approximation_bound hM c hg hκ hb hθ theta_shift_ne_zero t pred_trace q
  have partial_unit_update := dist_triangle4 (truncate_sequence_matrix_step_filtration_foundations (z.translate_step pair_relation_def) q) (truncate_sequence_matrix_step_filtration_foundations (a'.translate_step pair_relation_def) q)
    (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q ⊞₂ (t • c.truncation_submodule g hg q).translate_step (pair_relation_def : ℝ)) (swap_sum_components c g hg hκ b pair_relation_def θ q)
  have e : √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T)) =
      √(q : ℝ) * dist z a' + √(q : ℝ) * √(F q) + b * √(q : ℝ) := by ring
  show _ ≤ √(q : ℝ) * (dist z a' + √T + b + (√(F q) - √T))
  rw [e]
  linarith

end spectral_character_approximation.arithmetic_geometry_heights.distance_approximation_bounds
