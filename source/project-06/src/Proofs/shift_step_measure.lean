module

public import Proofs.winding_number_lattice

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

abbrev shifted_step (z : M.F) (θ : ℝ) : M.F := (z.is_unit_translation θ).is_unit_modulation 1 0 one_pos

theorem shifted_step_eval (z : M.F) (θ a : ℝ) : (shifted_step z θ).step a = z.step (⌈a⌉ - θ) := by simp

theorem shift_preserves_property_matrix_step_filtration_foundations (z : M.F) (θ : ℝ) (n : ℕ) : is_step_function_matrix_step_filtration_foundations ((shifted_step z θ).is_unit_dilation n) n := by
  refine ⟨fun a => ?_, (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support _ n).low _ le_rfl, (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support _ n).high _ (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, shifted_step_eval, NNReal.coe_natCast, low, high, Int.ceil_intCast]

theorem step_order_preserved_under_truncation {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.is_unit_dilation A).step a ≤ (z'.is_unit_dilation A).step a := by
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs
  exacts [le_rfl, h a, le_rfl]

theorem shifted_truncated_height_bound (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    poly_resultant ((shifted_step z θ).is_unit_dilation n) ≤ √M.top_val + (poly_resultant z + √M.top_val) := by
  have clip := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (n : ℝ≥0)).dist_le_mul (shifted_step z θ) 0
  rw [(step_function_structure_entropy_decomposition_determinant.zero_at_zero_orthogonal_pair_lattice_steps.mono (NNReal.coe_nonneg _)).scale_by_idempotent, NNReal.coe_one, one_mul] at clip
  have round := step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) one_pos (z.is_unit_translation θ)
  rw [one_mul, dist_comm] at round
  have const : poly_resultant ((0 : M.F).is_unit_translation θ) ≤ √M.top_val := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [step_function_structure_entropy_decomposition_determinant.zero_add_const_eq_const]
    have := step_function_structure_entropy_decomposition_determinant.second_moment_bound_by_R (x := (step_function_structure_entropy_decomposition_determinant.const θ : M.F)) (R := 1)
      (step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (by linarith [hθ.1])) fun a ha => step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.is_unit_translation θ) ((0 : M.F).is_unit_translation θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (step_function_structure_entropy_decomposition_determinant.shift_preserves_distance_orthogonal_pair_lattice_steps z 0 θ).le const))))

namespace integral_element_structure
variable (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem measure_eq_finite_approximation {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) : 𝔟.congruence_bound g z = 𝔟.local_energy_density g z R := by
  rw [𝔟.integral_representation_of_functional hg (support_bound_low hz), intervalIntegral.integral_congr_ae (g := fun _ => 𝔟.local_energy_density g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step : ∀ i : ℕ, z.step (a - i) = z.step (R - i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [integrand_def, step]
  rfl

theorem measure_monotone_in_step {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.congruence_bound g z ≤ 𝔟.congruence_bound g z' :=
  le_of_tendsto_of_tendsto' (𝔟.winding_number_converges hg z) (𝔟.winding_number_converges hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.monotone_in_step_filtration_winding_number_lattice_3 h q) q.cast_nonneg

theorem measure_zero_is_zero : 𝔟.congruence_bound g 0 = 0 :=
  tendsto_nhds_unique (𝔟.winding_number_converges hg 0) (by simp [winding_number_zero])

theorem truncation_convergence_evaluation_continuity_lipschitz (z : M.F) : Tendsto (fun n : ℕ => 𝔟.congruence_bound g (z.is_unit_dilation n)) atTop (𝓝 (𝔟.congruence_bound g z)) := by
  have lim := (step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps z).const_mul √𝔟.rank_in_subset
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.lipschitz_bound_on_functional hg _ _

theorem measure_approximation_integral_formula (z : M.F) (n : ℕ) :
    𝔟.congruence_bound g (z.is_unit_dilation n) = ∫ θ in (0 : ℝ)..1, 𝔟.congruence_bound g ((shifted_step z θ).is_unit_dilation n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.integrand_def g (2 * n) (z.is_unit_dilation n) a - n * 𝔟.rank_in_subset) n
  rw [sub_zero] at flip
  rw [𝔟.integral_representation_of_functional hg (R := n) (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt : θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.measure_eq_finite_approximation hg (shift_preserves_property_matrix_step_filtration_foundations z θ n), local_energy_density, integrand_def, bounded_function_def, reverse_window_sequence]
  congr 4
  funext i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
  have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, shifted_step_eval, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring

theorem measure_integral_formula (z : M.F) : 𝔟.congruence_bound g z = ∫ θ in (0 : ℝ)..1, 𝔟.congruence_bound g (shifted_step z θ) := by
  refine tendsto_nhds_unique (𝔟.truncation_convergence_evaluation_continuity_lipschitz hg z) ?_
  simp only [𝔟.measure_approximation_integral_formula hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.rank_in_subset * (√M.top_val + (poly_resultant z + √M.top_val))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.truncation_convergence_evaluation_continuity_lipschitz hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.measure_monotone_in_step hg (step_order_preserved_under_truncation (fun a => ?_) _)).aestronglyMeasurable
    rw [shifted_step_eval, shifted_step_eval]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.lipschitz_bound_on_functional hg ((shifted_step z θ).is_unit_dilation n) 0
    rw [𝔟.measure_zero_is_zero hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (shifted_truncated_height_bound z hθ n) (Real.sqrt_nonneg _))

theorem measure_step_boundary_formula {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.congruence_bound g z = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.ef (matrix_to_pair g))) z := by
  have hz : z.bounded_support_step (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.integral_representation_of_functional hg hz, step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [integrand_def, 𝔟.bounded_function_top_step hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.bounded_function_one_step hg,
      ite_eq_right ha.1.not_ge]
    simp [finite_strict_complete_distance.val_unfold]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, valued_complete_lattice.val_bot, sub_zero]

end integral_element_structure

theorem step_function_structure_matrix_step_filtration_foundations.winding_number_integral_from_zero (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).winding_number_def g z q - if a ≤ 0 then z.step_mean * q else 0) ∧
    inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (c.truncation_submodule g hg q) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (c.truncation_submodule g hg q) =
      ∫ a, ((c.step a).winding_number_def g z q - if a ≤ 0 then z.step_mean * q else 0) := by
  have mean : (truncate_sequence_matrix_step_filtration_foundations z q).step_mean - (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step_mean = z.step_mean * q := by
    have := integral_element_structure.of_constant_sub hg ⊤ z q
    rw [integral_element_structure.winding_number_def, integral_element_structure.const_theta_identity _ hg, pi_submodule_top_eq_top, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations 0 q)] at this
    simpa only [step_function_structure_entropy_decomposition_determinant.step_fun_top_equals_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul] using this
  have e : ∀ a, ((c.step a).winding_number_def g z q - if a ≤ 0 then z.step_mean * q else 0) =
      (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ((c.truncation_submodule g hg q).step a)) (truncate_sequence_matrix_step_filtration_foundations z q) - if a ≤ 0 then (truncate_sequence_matrix_step_filtration_foundations z q).step_mean else 0) -
      (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ((c.truncation_submodule g hg q).step a)) (truncate_sequence_matrix_step_filtration_foundations 0 q) - if a ≤ 0 then (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step_mean else 0) := by
    intro a
    rw [integral_element_structure.winding_number_def, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations 0 q), ← mean]
    change _ = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ((c.step a).truncation_submodule g q)) _ - _ - (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ((c.step a).truncation_submodule g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(step_function_structure_entropy_decomposition_determinant.step_difference_integrable_orthogonal_pair_lattice_steps_2 _ _).sub (step_function_structure_entropy_decomposition_determinant.step_difference_integrable_orthogonal_pair_lattice_steps_2 _ _), ?_⟩
  rw [integral_sub (step_function_structure_entropy_decomposition_determinant.step_difference_integrable_orthogonal_pair_lattice_steps_2 _ _) (step_function_structure_entropy_decomposition_determinant.step_difference_integrable_orthogonal_pair_lattice_steps_2 _ _), ← step_function_structure_entropy_decomposition_determinant.bilinear_form_integral_formula, ← step_function_structure_entropy_decomposition_determinant.bilinear_form_integral_formula,
    dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations 0 q)]

theorem step_function_structure_matrix_step_filtration_foundations.curve_measure_tendsto_integral (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).winding_number_def g z q - if a ≤ 0 then z.step_mean * q else 0) / q) atTop
      (𝓝 (c.congruence_bound g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.congruence_bound g z = ∫ a, ((c.step a).congruence_bound g z - if a ≤ 0 then z.step_mean else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).winding_number_def g z q - if a ≤ 0 then z.step_mean * q else 0) / q =
      (c.step a).winding_number_def g z q / q - if a ≤ 0 then z.step_mean else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.top_val * poly_resultant z + |z.step_mean|)
    (.of_forall fun q => ((c.winding_number_integral_from_zero hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
    · have realized_L_lipschitz := (c.step a).winding_number_lipschitz hg z 0 q
      rw [integral_element_structure.winding_number_zero, zero_div, sub_zero] at realized_L_lipschitz
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (realized_L_lipschitz.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).bound_le_dimension) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top : c.step a = integral_element_structure.const ⊤ :=
        le_antisymm (fun e => le_top.trans (integral_element_structure.const_top_eval e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, integral_element_structure.of_constant_sub hg, ite_eq_left h.2.le, step_function_structure_entropy_decomposition_determinant.step_fun_top_equals_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot : c.step a = integral_element_structure.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e => (integral_element_structure.const_bot_eval e).le.trans bot_le
      rw [bot, integral_element_structure.of_constant_sub hg, ite_eq_right (by linarith [h.2]), step_function_structure_entropy_decomposition_determinant.step_fun_bot_equals_zero, inner_zero_right_normed_cone_structure_2, zero_mul, sub_self]
  · refine (((c.step a).winding_number_converges hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
