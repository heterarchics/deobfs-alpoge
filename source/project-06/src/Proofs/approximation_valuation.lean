module

public import Proofs.shear_frame_construction
import Proofs.lattice_element_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space lattice_element_bounds_and_evaluations
set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.top_val = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem error_term_nonneg_probabilistic_independence_bounds_2 (σ) : 0 ≤ scaled_frame_scalar hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [collision_term_injective_case hM h]
    exact mul_nonneg (sq_nonneg _) (cone_val_nonneg _)
  · rw [collision_term_non_injective_zero hM h]
omit [Nonempty ι] in
theorem approximation_in_ball (σ s) : step_function_bounded_support_probabilistic_independence_bounds (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) (r * ϑ) := norm_bound_predicate hM σ s
omit [Nonempty ι] in
theorem approximation_val_independent_of_s (σ s s') : poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) = poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)]
    simp only [squared_norm_expansion_lattice_element_bounds_and_evaluations hM h, first_component_expansion hM h, norm_sq_eq_inner_lattice_element_bounds_and_evaluations]
  · rw [scaled_frame_vector_non_injective_vanishing hM h, scaled_frame_vector_non_injective_vanishing hM h]
omit [Nonempty ι] in
theorem valuation_lower_bound_probabilistic_independence_bounds (h_threshold_pos : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : step_function_periodic_bounded z₀ ϑ (r * ϑ)) (hu : ∀ i a, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ((z i).step a)) u = inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (z₀.step a)) u) (s : K) :
    inner_product_form z₀ u ≤ inner_product_form (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) u := by
  have pos := matrix_step_filtration_foundations.rank_by_counting_less (build_frame_data_probabilistic_independence_bounds_2 _ h (approximation_step_frobenius_approximation_convergence ϑ r z σ)) _ (pair_s_one_ne_zero s) u
  rw [evaluation_step_decomposition h_threshold_pos h₀, dist_symm_normed_cone_structure (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s), linear_form_update_injective hM h, dist_symm_normed_cone_structure u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] in
theorem valuation_equality_probabilistic_independence_bounds (h_threshold_pos : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : step_function_periodic_bounded z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s).step_mean = z₀.step_mean := by
  have hm : top_val (M.Sub Unit) = 1 := hM
  have digit_weight := evaluation_step_decomposition h_threshold_pos h₀ (step_function_structure_entropy_decomposition_determinant.const 1)
  simp only [step_function_structure_entropy_decomposition_determinant.mass_const, dist_symm_normed_cone_structure _ (step_function_structure_entropy_decomposition_determinant.const 1), step_function_structure_entropy_decomposition_determinant.pairing_const_left, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, hm, one_mul, mul_one] at digit_weight
  rw [first_component_expansion hM h, digit_weight]
  simp only [approximation_step_frobenius_approximation_convergence, step_submodule_probabilistic_independence_bounds_2, hu]
  rfl

private theorem sum_squared_bound {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem norm_power_inequality_valuation_height_bounds_5 {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem expected_error_bound_probabilistic_independence_bounds_2 (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, inner_product_form (z i) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν i))) + scaled_frame_scalar hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (expected_value_bound_lattice_element_bounds_and_evaluations hM h_threshold_pos hν hz).trans (sum_squared_bound (by norm_num) (step_oscillation_nonneg hν) hπ)
theorem existence_of_error_function (L : valuation_extension_structure M hM) (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) (L.eval_at_point_integrated_degree_energy s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := step_oscillation_nonneg hν
  have hπ₁ := norm_power_inequality_valuation_height_bounds_5 one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := expected_error_bound_lattice_element_bounds_and_evaluations_2 h_threshold_pos hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (sum_squared_bound (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : finite_strict_complete_distance.{0} K} (hN : N.top_val = 1) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A)

omit [Infinite K] in
private theorem isometry_preserves_distance_integrated_degree_energy_2 (x y : M.F) : dist (finite_strict_complete_distance.cone_maps_to_cone φ hφ x) (finite_strict_complete_distance.cone_maps_to_cone φ hφ y) = dist x y :=
  step_function_structure_entropy_decomposition_determinant.map_preserves_distance_orthogonal_pair_lattice_steps_2 _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem approximation_commutes_with_isometry (h_threshold_pos : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    scaled_frame_vector_probabilistic_independence_bounds_2 hN ν ϑ r (fun i => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z i)) σ s = finite_strict_complete_distance.cone_maps_to_cone φ hφ (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) := by
  have hom := matrix_step_filtration_foundations.eval_map_commutes_matrix_step_filtration_foundations φ hφ (build_frame_data_probabilistic_independence_bounds_2 _ h (approximation_step_frobenius_approximation_convergence ϑ r z σ))
    (build_frame_data_probabilistic_independence_bounds_2 _ h (approximation_step_frobenius_approximation_convergence ϑ r (fun i => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [scaled_frame_vector_injective_case hN h, scaled_frame_vector_injective_case hM h, hom]
    ext1
    funext a
    simp only [finite_strict_complete_distance.cone_maps_to_cone, step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div h_threshold_pos.ne', step_function_structure_entropy_decomposition_determinant.map_step_eq_apply]
  · ext1
    funext a
    change (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (φ.app Unit (approximation_step_frobenius_approximation_convergence ϑ r z σ v))).step a = φ.app Unit ((step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)).step a)
    simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem dual_main_dichotomy (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := norm_power_inequality_valuation_height_bounds_5 two_ne_zero (by norm_num) (step_oscillation_nonneg hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * option_condition ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, option_condition ν σ) ≤ 1 / 4 := (expected_indicator_bound hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [option_condition, h] using hσ⟩
  · simp only [option_condition, h, ite_false] at hσ
    linarith [h₀ σ]

private theorem cross_module_distance_bound (L : valuation_extension_structure M hM) (L' : valuation_extension_structure N hN) (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ))
    (hz' : ∀ i, step_function_periodic_bounded (finite_strict_complete_distance.cone_maps_to_cone φ hφ (z i)) ϑ (r * ϑ)) {ξ : step_function_structure_entropy_decomposition_determinant L.S} {index_map_x : step_function_structure_entropy_decomposition_determinant L'.S} (hξ : L.quadratic_energy_minimizer ν ϑ z ξ)
    (neg_varpi_le_xi : L'.quadratic_energy_minimizer ν ϑ (fun i => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z i)) index_map_x) (s : K) :
    dist (finite_strict_complete_distance.cone_maps_to_cone φ hφ (L.eval_at_point_integrated_degree_energy s ξ)) (L'.eval_at_point_integrated_degree_energy s index_map_x) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := existence_of_error_function hM L h_threshold_pos hν hπ hz hξ
  obtain ⟨e', h_fiber_stalk_iso, e₁', e₂'⟩ := existence_of_error_function hN L' h_threshold_pos hν hπ hz' neg_varpi_le_xi
  obtain ⟨σ, h, hσ⟩ := dual_main_dichotomy hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (h_fiber_stalk_iso σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← isometry_preserves_distance_integrated_degree_energy_2 φ hφ] at h₁
  rw [approximation_commutes_with_isometry hM hN φ hφ h_threshold_pos h] at h₂
  refine (dist_triangle_left _ _ (finite_strict_complete_distance.cone_maps_to_cone φ hφ (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (finite_strict_complete_distance.cone_maps_to_cone φ hφ (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s)) (finite_strict_complete_distance.cone_maps_to_cone φ hφ (L.eval_at_point_integrated_degree_energy s ξ)) -
    dist (finite_strict_complete_distance.cone_maps_to_cone φ hφ (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s)) (L'.eval_at_point_integrated_degree_energy s index_map_x))]
end Compare

omit hM in
private theorem perturbed_point_close_approximation {hM : M.top_val = 1} (L : valuation_extension_structure M hM) (h_threshold_pos : (0 : ℝ) < ϑ) (hν : ultraproduct_transfer_framework ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) R) {ξ : step_function_structure_entropy_decomposition_determinant L.S}
    (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) : ∃ ζ, L.quadratic_energy_minimizer ν ϑ (fun i => (z i).is_unit_modulation ϑ 0 h_threshold_pos) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : top_val (M.Sub Unit) = 1 := hM
  have hπ₀ := step_oscillation_nonneg hν
  have hπ₁ := norm_power_inequality_valuation_height_bounds_5 one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.existence_of_optimal_center hν h_threshold_pos (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (step_preserves_boundedness h_threshold_pos (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.realized_L_lipschitz hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using step_function_structure_entropy_decomposition_determinant.floor_shift_dist_bound (θ := 0) h_threshold_pos (z i)

theorem homomorphism_preserves_approximation_distance {N : finite_strict_complete_distance.{0} K} (hN : N.top_val = 1) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (L : valuation_extension_structure M hM) (L' : valuation_extension_structure N hN)
    (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) R) {ξ : step_function_structure_entropy_decomposition_determinant L.S} {index_map_x : step_function_structure_entropy_decomposition_determinant L'.S} (hξ : L.quadratic_energy_minimizer ν ϑ z ξ)
    (neg_varpi_le_xi : L'.quadratic_energy_minimizer ν ϑ (fun i => finite_strict_complete_distance.cone_maps_to_cone φ hφ (z i)) index_map_x) (s : K) :
    dist (finite_strict_complete_distance.cone_maps_to_cone φ hφ (L.eval_at_point_integrated_degree_energy s ξ)) (L'.eval_at_point_integrated_degree_energy s index_map_x) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := h_threshold_pos
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (finite_strict_complete_distance.cone_maps_to_cone φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := perturbed_point_close_approximation L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := perturbed_point_close_approximation L' pos hν hπ hr' hz' neg_varpi_le_xi
  have digit_weight := cross_module_distance_bound hM hN φ hφ L L' h_threshold_pos hν hπ (by exact_mod_cast hr₁)
    (fun i => step_preserves_boundedness pos (hz i) hr') (fun i => step_preserves_boundedness pos (hz' i) hr') hζ hζ' s
  have h₁ := (isometry_preserves_distance_integrated_degree_energy_2 φ hφ _ _).trans_le ((L.shift_is_nonexpansive_integrated_degree_energy_2 s ξ ζ).trans d)
  have h₂ := (L'.shift_is_nonexpansive_integrated_degree_energy_2 s index_map_x ζ').trans d'
  have h₃ := dist_triangle4_right (finite_strict_complete_distance.cone_maps_to_cone φ hφ (L.eval_at_point_integrated_degree_energy s ξ)) (L'.eval_at_point_integrated_degree_energy s index_map_x) (finite_strict_complete_distance.cone_maps_to_cone φ hφ (L.eval_at_point_integrated_degree_energy s ζ)) (L'.eval_at_point_integrated_degree_energy s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end entropy_decomposition_determinant.probabilistic_independence_bounds
