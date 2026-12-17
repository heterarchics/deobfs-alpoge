module

public import Proofs.scaled_frame_collision

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
open normed_smul_metric_space Finset

theorem interval_integral_bounded_by_ennreal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {hM : M.top_val = 1} (L : valuation_extension_structure M hM)

theorem eval_preserves_first_component (s : K) (ξ : step_function_structure_entropy_decomposition_determinant L.S) : (L.eval_at_point_integrated_degree_energy s ξ).step_mean = ξ.step_mean := step_function_structure_entropy_decomposition_determinant.map_mean_preserved _ _ _ ξ

theorem gen_sub_iterate {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : step_function_structure_entropy_decomposition_determinant L.S, (∀ s, L.eval_at_point_integrated_degree_energy s H = (canonical_cone_element hM hc U).ef (s, 1)) ∧ L.integrated_degree H ≤ ENNReal.ofReal (canonical_cone_element hM hc U).sup_value ∧
      ∀ (ξ : step_function_structure_entropy_decomposition_determinant L.S) (R : ℝ), 0 ≤ R → step_function_bounded_support_probabilistic_independence_bounds ξ R → L.integrated_degree ξ ≠ ∞ →
        ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)) (L.eval_at_point_integrated_degree_energy (c v) ξ) - (L.integrated_degree ξ).toReal ≤ inner_product_form ξ H := by
  obtain ⟨H, homogeneous_form_eval_diophantine_approximation_main_2, main_theorem_assembly_3, total_coeff_degree⟩ := L.hn (build_frame_data_probabilistic_independence_bounds_2 c hc U)
  have ev : ∀ s, L.eval_at_point_integrated_degree_energy s H = (canonical_cone_element hM hc U).ef (s, 1) := fun s => step_function_structure_entropy_decomposition_determinant.ext (funext (homogeneous_form_eval_diophantine_approximation_main_2 s))
  refine ⟨H, ev, main_theorem_assembly_3, fun ξ R hR hξ fin => ?_⟩
  have mean : H.step_mean = ∑ v, val (U v) := by rw [← eval_preserves_first_component L 0, ev, norm_eq_sum_val]
  have node : ∀ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)) (L.eval_at_point_integrated_degree_energy (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ((L.eval_at_point_integrated_degree_energy (c v) ξ).step a)) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)) := fun v => by
    have := (L.shift_preserves_radius_bound (c v)).2 hξ
    rw [dist_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.integration_by_parts_step hR this.1 this.2, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val]
  have is_step_fn_2 := fun v => step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 (L.eval_at_point_integrated_degree_energy (c v) ξ) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)) (-R) R
  have h_integrable_sq_error := step_function_structure_entropy_decomposition_determinant.interval_integrable_step_composition_orthogonal_pair_lattice_steps_2 ξ H (-R) R
  have z3_satisfies_property_R1 : IntervalIntegrable (fun a => ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule ((L.eval_at_point_integrated_degree_energy (c v) ξ).step a)) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => is_step_fn_2 v).congr fun a _ => by simp
  have key := interval_integral_bounded_by_ennreal (by linarith) (z3_satisfies_property_R1.sub h_integrable_sq_error) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := total_coeff_degree U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub z3_satisfies_property_R1 h_integrable_sq_error, intervalIntegral.integral_finsetSum fun v _ => is_step_fn_2 v] at key
  rw [step_function_structure_entropy_decomposition_determinant.integration_by_parts_step hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, valuation_extension_structure.integrated_degree]
  linarith

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : step_function_structure_entropy_decomposition_determinant L.S}

def auxiliary_sum_expression_lattice_element_bounds_and_evaluations (L : valuation_extension_structure M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : step_function_structure_entropy_decomposition_determinant L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.step_mean + ϑ * (∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (L.eval_at_point_integrated_degree_energy (ν (σ v)) ξ) - (L.integrated_degree ξ).toReal)

theorem expectation_equals_target (h_threshold_pos : 0 < ϑ) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) (ξ : step_function_structure_entropy_decomposition_determinant L.S) :
    (𝔼 σ : Fin (2 * r) → ι, auxiliary_sum_expression_lattice_element_bounds_and_evaluations L ν ϑ r z ξ σ) = L.linear_energy_functional ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (L.eval_at_point_integrated_degree_energy (ν (σ v)) ξ)) =
      𝔼 i, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (step_submodule_probabilistic_independence_bounds_2 ϑ r (z i) v)) (L.eval_at_point_integrated_degree_energy (ν i) ξ) := fun v =>
    expectation_eval_eq_mean (fun i => inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (step_submodule_probabilistic_independence_bounds_2 ϑ r (z i) v)) (L.eval_at_point_integrated_degree_energy (ν i) ξ)) v
  have digit_weight : ∀ i, inner_product_form (z i) (L.eval_at_point_integrated_degree_energy (ν i) ξ) =
      -(r * ϑ) * ξ.step_mean + ϑ * ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (step_submodule_probabilistic_independence_bounds_2 ϑ r (z i) v)) (L.eval_at_point_integrated_degree_energy (ν i) ξ) := fun i => by
    rw [evaluation_step_decomposition h_threshold_pos (hz i), eval_preserves_first_component]
    rfl
  simp only [auxiliary_sum_expression_lattice_element_bounds_and_evaluations, valuation_extension_structure.linear_energy_functional, digit_weight, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem auxiliary_expression_upper_bound_lattice_element_bounds_and_evaluations_2 (hξ : step_function_bounded_support_probabilistic_independence_bounds ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : auxiliary_sum_expression_lattice_element_bounds_and_evaluations L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : top_val (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have poly_resultant := ball_norm_bound L.top_val_eq_one h₀ hξ
  have mean := (abs_le.1 ((abs_v_bounded_by_R L.top_val_eq_one ξ).trans poly_resultant)).1
  have eval_sum_or_single := sum_le_card_nsmul univ (fun v => inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (L.eval_at_point_integrated_degree_energy (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((evaluation_bounded_by_norm hm _ _).trans ((L.shift_preserves_norm _ ξ).trans_le poly_resultant))
  rw [card_fin, nsmul_eq_mul] at eval_sum_or_single
  push_cast at eval_sum_or_single
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.integrated_degree ξ).toReal_nonneg).trans eval_sum_or_single) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [auxiliary_sum_expression_lattice_element_bounds_and_evaluations]
  linarith

theorem ball_membership_propagation (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, step_function_bounded_support_probabilistic_independence_bounds (z i) (r * ϑ))
    (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) : step_function_bounded_support_probabilistic_independence_bounds ξ (r * ϑ) := by
  obtain ⟨index_map_x, h', range⟩ := L.existence_of_optimal_center hν (show (0 : ℝ) < ϑ from h_threshold_pos) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ index_map_x ≤ 0 := by simpa using hξ.realized_L_lipschitz h'
  rwa [dist_le_zero.1 this]

theorem exists_approximate_lattice_element (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) (range : step_function_bounded_support_probabilistic_independence_bounds ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : step_function_structure_entropy_decomposition_determinant L.S, (∀ s, L.eval_at_point_integrated_degree_energy s Ξ = scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ defect_at_b hM ν ϑ r z σ + poly_resultant ξ ^ 2 - auxiliary_sum_expression_lattice_element_bounds_and_evaluations L ν ϑ r z ξ σ := by
  obtain ⟨H, homogeneous_form_eval_diophantine_approximation_main_2, main_theorem_assembly_3, total_coeff_degree⟩ := gen_sub_iterate L h (approximation_step_frobenius_approximation_convergence ϑ r z σ)
  have ev : ∀ s, L.eval_at_point_integrated_degree_energy s ((ϑ • H).is_unit_translation (-(r * ϑ))) = scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s := fun s => by
    rw [L.shift_commutes_with_translation, L.smul_integrated_degree_energy, homogeneous_form_eval_diophantine_approximation_main_2, scaled_frame_vector_injective_case hM h]
  refine ⟨_, ev, ?_⟩
  have evaluate_component_probabilistic_independence_bounds : L.integrated_degree H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top main_theorem_assembly_3
  have h_integrated_degree : L.integrated_degree ((ϑ • H).is_unit_translation (-(r * ϑ))) = ϑ * L.integrated_degree H := by rw [L.norm_invariant_under_translation_integrated_degree_energy, L.norm_homogeneous]
  have up := hξ.optimal_center_energy_bound (ζ := (ϑ • H).is_unit_translation (-(r * ϑ))) (h_integrated_degree ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top evaluate_component_probabilistic_independence_bounds)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (cone_val_nonneg _) main_theorem_assembly_3) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (total_coeff_degree ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : inner_product_form ((ϑ • H).is_unit_translation (-(r * ϑ))) ξ = ϑ * inner_product_form ξ H + -(r * ϑ) * ξ.step_mean := by
    rw [step_function_structure_entropy_decomposition_determinant.pairing_add_const_right, bregman_smul_left, dist_symm_normed_cone_structure]
  simp only [valuation_extension_structure.linear_energy_functional, ev, h_integrated_degree, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [dist_sq_formula_geodesic_square_embedding, defect_at_b, ← ev 0, L.shift_preserves_norm, collision_term_injective_case hM h, auxiliary_sum_expression_lattice_element_bounds_and_evaluations]
  linarith

theorem expected_error_bound_lattice_element_bounds_and_evaluations_2 (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ))
    (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) (L.eval_at_point_integrated_degree_energy s ξ) ^ 2 ≤ err σ := by
  have range := ball_membership_propagation h_threshold_pos hν hπ (fun i => (hz i).2) hξ
  have of_target : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) (L.eval_at_point_integrated_degree_energy s ξ) ^ 2 ≤
      defect_at_b hM ν ϑ r z σ + poly_resultant ξ ^ 2 - auxiliary_sum_expression_lattice_element_bounds_and_evaluations L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, h_stabilizer_3⟩ := exists_approximate_lattice_element hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.shift_is_nonexpansive_integrated_degree_energy_2 s Ξ ξ) 2).trans h_stabilizer_3
  refine ⟨fun σ => defect_at_b hM ν ϑ r z σ + poly_resultant ξ ^ 2 - auxiliary_sum_expression_lattice_element_bounds_and_evaluations L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * option_condition ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [option_condition, h] using (sq_nonneg _).trans (of_target σ h 0)
    · have := auxiliary_expression_upper_bound_lattice_element_bounds_and_evaluations_2 (ν := ν) (z := z) range σ
      simp only [option_condition, h, ite_false, energy_non_injective_zero hM h]
      linarith [sq_nonneg (poly_resultant ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, expectation_equals_target h_threshold_pos hz,
      hξ.optimal_center_energy_equals_squared_radius]
    have h₁ := expected_value_bound_lattice_element_bounds_and_evaluations hM h_threshold_pos hν hz
    have h₂ := mul_le_mul_of_nonneg_left (expected_indicator_bound (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [option_condition, h] using of_target σ h s

end entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
