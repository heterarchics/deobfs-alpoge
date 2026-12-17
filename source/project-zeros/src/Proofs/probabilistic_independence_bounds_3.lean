module

public import Proofs.shear_frame_submodule
import Proofs.adelic_point_height_bounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space lattice_element_bounds_and_evaluations
variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι]
variable [Nonempty ι] (hM : M.top_val = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] in
theorem error_term_nonneg_probabilistic_independence_bounds_3 (σ) : 0 ≤ frame_squared_weight hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injective_formula_lattice_element_bounds_and_evaluations_3 hM h]; exact mul_nonneg (sq_nonneg _) (chain_element_nonneg _)
  · rw [collision_term_non_injective_zero hM h]
omit [Nonempty ι] in
theorem approximation_in_ball (σ s) : step_function_threshold_probabilistic_independence_bounds (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) (r * ϑ) := energy_bound_at_threshold hM σ s
omit [Nonempty ι] in
theorem independent_of_s_probabilistic_independence_bounds (σ s s') : norm_from_origin (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) = norm_from_origin (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · refine (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 ?_
    rw [squared_expansion_lattice_element_bounds_and_evaluations hM h, squared_expansion_lattice_element_bounds_and_evaluations hM h, formula_lattice_element_bounds_and_evaluations hM h, formula_lattice_element_bounds_and_evaluations hM h, construction_squared_norm_identity,
      construction_squared_norm_identity]
  · rw [non_injective_zero hM h, non_injective_zero hM h]
omit [Nonempty ι] in
theorem step_value_lower_bound (h_threshold_pos : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ u : M.F) (h₀ : step_function_periodic_bounded z₀ ϑ (r * ϑ))
    (hu : ∀ i a, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((z i).step a)) u = inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (z₀.step a)) u) (s : K) :
    inner_product_form z₀ u ≤ inner_product_form (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) u := by
  have key : ∑ v : Fin (2 * r), inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (z₀.step (((v : ℕ) + 1 - r) * ϑ))) u ≤
      inner_product_form ((canonical_cone_element hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).support_pair (s, 1)) u :=
    (Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm).trans_le
      (matrix_step_filtration_foundations.u0_lower_bound (build_frame_data_probabilistic_independence_bounds_3 (ν ∘ σ) h (approximation_step_frobenius_approximation_convergence ϑ r z σ)) (s, 1) (one_point_coord_nonzero s) u)
  have := mul_le_mul_of_nonneg_left key ϑ.coe_nonneg
  rw [step_function_identity_lattice_element_bounds_and_evaluations h_threshold_pos h₀ u, inner_symm_normed_cone_structure _ u, expansion_lattice_element_bounds_and_evaluations hM h, inner_symm_normed_cone_structure u]
  exact (add_le_add_iff_left _).2 this
omit [Nonempty ι] in
theorem preserved (h_threshold_pos : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (z₀ : M.F) (h₀ : step_function_periodic_bounded z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a))
    (s : K) : (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s).step_mean = z₀.step_mean := by
  have witt_vector_iterated_verschiebung : val (⊤ : M.Sub Unit) = 1 := hM
  have e := step_function_identity_lattice_element_bounds_and_evaluations h_threshold_pos h₀ (step_function_structure_entropy_decomposition_determinant.of_submodule ⊤)
  simp only [step_function_structure_entropy_decomposition_determinant.pairing_of_L_eq_inf_val, inf_top_eq, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, witt_vector_iterated_verschiebung] at e
  rw [inner_symm_normed_cone_structure, step_function_structure_entropy_decomposition_determinant.step_top_eq_const_one, step_function_structure_entropy_decomposition_determinant.pairing_const_left, one_mul] at e
  rw [formula_lattice_element_bounds_and_evaluations hM h, e, mul_one]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun v _ => hu (σ v) _))
private theorem optimal_upper_bound {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have := Nat.cast_nonneg (α := ℝ) r
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hc) (mul_nonneg (pow_nonneg this 4) hπ₀))
    (sq_nonneg (ϑ : ℝ)), mul_nonneg (mul_nonneg this (sub_nonneg.2 hπ)) (sq_nonneg (ϑ : ℝ))]
private theorem power_pi_bound {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π)
    (hπ : 80 * r ^ 3 * π ≤ 1) : 80 * r ^ m * π ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [hm₀]
  · have : (r : ℝ) ^ m ≤ r ^ 3 := pow_le_pow_right₀ (by exact_mod_cast hr) hm
    nlinarith
private theorem linear_pi_bound (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) : 2 * r * π ≤ 1 := by
  have := power_pi_bound one_ne_zero (by norm_num) hπ₀ hπ
  rw [pow_one] at this
  nlinarith [mul_nonneg (Nat.cast_nonneg r) hπ₀]
theorem expected_error_bound_probabilistic_independence_bounds_3 (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (norm_from_origin (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, inner_product_form (z i) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν i))) + frame_squared_weight hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (expected_energy_upper_bound_lattice_element_bounds_and_evaluations hM h_threshold_pos hν hz).trans (optimal_upper_bound (by norm_num) (pi_nonneg_x hν) hπ)
theorem existence_error_function (L : term_znkbkc M hM) (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s,
        dist (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) (L.eval_at_point_integrated_degree_energy s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := pi_nonneg_x hν
  obtain ⟨err, p, m, d⟩ := expected_error_bound_lattice_element_bounds_and_evaluations_3 h_threshold_pos hν (linear_pi_bound hπ₀ hπ) hz hξ
  exact ⟨err, p, m.trans (optimal_upper_bound (by norm_num) hπ₀ hπ), d⟩
section Compare
variable {N : finite_strict_complete_distance.{0} K} (hN : N.top_val = 1) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
  (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A)
omit [Infinite K] in
private theorem isometry_preserves_distance_integrated_degree_energy_3 (x y : M.F) :
    dist (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x) (finite_strict_complete_distance.lift_filter_from_submodule φ hφ y) = dist x y :=
  (finite_strict_complete_distance.map_is_isometry_matroid_filtration_valuation φ hφ).dist_eq x y
omit [Fintype ι] [Nonempty ι] in
private theorem construction_commutes_with_isometry (h_threshold_pos : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ))
    (s : K) : scaled_frame_vector_probabilistic_independence_bounds_3 hN ν ϑ r (fun i => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z i)) σ s =
      finite_strict_complete_distance.lift_filter_from_submodule φ hφ (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) := by
  rw [injective_formula_lattice_element_bounds_and_evaluations_2 hN h, injective_formula_lattice_element_bounds_and_evaluations_2 hM h, canonical_cone_element,
    matrix_step_filtration_foundations.eval_map_under_hom φ hφ (build_frame_data_probabilistic_independence_bounds_3 (ν ∘ σ) h (approximation_step_frobenius_approximation_convergence ϑ r z σ)) _ rfl
      (fun v => (step_function_structure_entropy_decomposition_determinant.f_preserves_step _ _ _ _).symm), ← finite_strict_complete_distance.map_preserves_smul]
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => rfl)
omit [Field K] [Infinite K] in
private theorem dense_nonempty (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ} (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) :
    ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  by_contra! kernel_nonzero_2
  have low : ∀ σ, 2 * B - 2 * B * option_condition ν σ ≤ f σ := fun σ => by
    by_cases h : Function.Injective (ν ∘ σ)
    · simp [option_condition, h, (kernel_nonzero_2 σ h).le]
    · simp [option_condition, h, h₀ σ]
  have e := Finset.expect_le_expect (s := Finset.univ) fun σ _ => low σ
  simp only [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const] at e
  have b := mul_le_mul_of_nonneg_left (expected_indicator_bound (r := r) hν) hB.le
  have c := mul_le_mul_of_nonneg_left (power_pi_bound two_ne_zero (by norm_num) (pi_nonneg_x hν) hπ)
    hB.le
  nlinarith
private theorem dist_bound_via_homomorphism (L : term_znkbkc M hM) (L' : term_znkbkc N hN) (h_threshold_pos : 0 < ϑ)
    (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ))
    (hz' : ∀ i, step_function_periodic_bounded (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z i)) ϑ (r * ϑ)) {ξ : step_function_structure_entropy_decomposition_determinant L.S} {index_map_x : step_function_structure_entropy_decomposition_determinant L'.S}
    (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) (neg_varpi_le_xi : L'.quadratic_energy_minimizer ν ϑ (fun i => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z i)) index_map_x) (s : K) :
    dist (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (L.eval_at_point_integrated_degree_energy s ξ)) (L'.eval_at_point_integrated_degree_energy s index_map_x) ≤ 7 * √r * ϑ := by
  obtain ⟨e₁, p₁, m₁, d₁⟩ := existence_error_function hM L h_threshold_pos hν hπ hz hξ
  obtain ⟨e₂, p₂, m₂, d₂⟩ := existence_error_function hN L' h_threshold_pos hν hπ hz' neg_varpi_le_xi
  have hB : (0 : ℝ) < 10 * r * ϑ ^ 2 := by
    have : (0 : ℝ) < ϑ := h_threshold_pos
    have : (0 : ℝ) < r := by exact_mod_cast hr
    positivity
  obtain ⟨σ, hσ, hf⟩ := dense_nonempty hν hπ hB (f := fun σ => e₁ σ + e₂ σ)
    (fun σ => add_nonneg (p₁ σ) (p₂ σ)) (by simp only [Finset.expect_add_distrib]; linarith)
  have a₁ := d₁ σ hσ s
  have a₂ := d₂ σ hσ s
  rw [construction_commutes_with_isometry hM hN φ hφ h_threshold_pos hσ s] at a₂
  have partial_unit_update := dist_triangle (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (L.eval_at_point_integrated_degree_energy s ξ))
    (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s)) (L'.eval_at_point_integrated_degree_energy s index_map_x)
  rw [isometry_preserves_distance_integrated_degree_energy_3, dist_comm (L.eval_at_point_integrated_degree_energy s ξ)] at partial_unit_update
  have hS : (7 * √(r : ℝ) * ϑ) ^ 2 = 49 * r * ϑ ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  refine partial_unit_update.trans (abs_le_of_sq_le_sq' ?_
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ϑ.coe_nonneg)).2
  rw [hS]
  nlinarith [sq_nonneg (dist (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) (L.eval_at_point_integrated_degree_energy s ξ) -
    dist (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s)) (L'.eval_at_point_integrated_degree_energy s index_map_x))]
end Compare
omit hM in
private theorem exists_nearby_approximate_configuration {hM : M.top_val = 1} (L : term_znkbkc M hM) (h_threshold_pos : (0 : ℝ) < ϑ)
    (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ)
    (hz : ∀ i, step_function_threshold_probabilistic_independence_bounds (z i) R) {ξ : step_function_structure_entropy_decomposition_determinant L.S} (hξ : L.quadratic_energy_minimizer ν ϑ z ξ) :
    ∃ ζ, L.quadratic_energy_minimizer ν ϑ (fun i => (z i).quantize_step ϑ 0 h_threshold_pos) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : top_val (M.Sub Unit) = 1 := hM
  have h₂ := linear_pi_bound (pi_nonneg_x hν) hπ
  obtain ⟨ζ, hζ, -⟩ := L.chain_has_minimum hν h_threshold_pos (R := r * ϑ) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_right h₂ h_threshold_pos.le]) _
    fun i => (step_preserves_bound h_threshold_pos (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.minimizer_stability hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using step_function_structure_entropy_decomposition_determinant.approx_point_within_delta h_threshold_pos (z i) (θ := 0)
theorem dist_bound_via_homomorphism_general {N : finite_strict_complete_distance.{0} K} (hN : N.top_val = 1) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.is_pow_of_succ (M := N) (φ.app Unit A) = finite_strict_complete_distance.is_pow_of_succ A) (L : term_znkbkc M hM)
    (L' : term_znkbkc N hN) (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ}
    (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (hz : ∀ i, step_function_threshold_probabilistic_independence_bounds (z i) R) {ξ : step_function_structure_entropy_decomposition_determinant L.S}
    {index_map_x : step_function_structure_entropy_decomposition_determinant L'.S} (hξ : L.quadratic_energy_minimizer ν ϑ z ξ)
    (neg_varpi_le_xi : L'.quadratic_energy_minimizer ν ϑ (fun i => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z i)) index_map_x) (s : K) :
    dist (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (L.eval_at_point_integrated_degree_energy s ξ)) (L'.eval_at_point_integrated_degree_energy s index_map_x) ≤ 9 * √r * ϑ := by
  have h_eval_split_def : (0 : ℝ) < ϑ := h_threshold_pos
  have r₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith : 1 * (ϑ : ℝ) ≤ r * ϑ) h_eval_split_def
  have hR' : R ≤ r * ϑ := by linarith
  have cone_maps_preserves_bound : ∀ x : M.F, step_function_threshold_probabilistic_independence_bounds x R → step_function_threshold_probabilistic_independence_bounds (finite_strict_complete_distance.lift_filter_from_submodule φ hφ x) R := fun x hx =>
    ⟨(congrArg (φ.app Unit) hx.1).trans φ.hom_map_top_hom_submodule_lattice_action_3,
      fun a ha => (congrArg (φ.app Unit) (hx.2 a ha)).trans φ.hom_map_bot_hom_submodule_lattice_action_3⟩
  obtain ⟨ζ, hζ, h_approx_close⟩ := exists_nearby_approximate_configuration L h_eval_split_def hν hπ hR' hz hξ
  obtain ⟨ζ', hζ', h_close_approx⟩ := exists_nearby_approximate_configuration L' h_eval_split_def hν hπ hR'
    (z := fun i => finite_strict_complete_distance.lift_filter_from_submodule φ hφ (z i)) (fun i => cone_maps_preserves_bound _ (hz i)) neg_varpi_le_xi
  have c := dist_bound_via_homomorphism hM hN φ hφ L L' h_threshold_pos hν hπ ((Nat.cast_pos (α := ℝ)).1 (by linarith))
    (fun i => step_preserves_bound h_eval_split_def (hz i) hR')
    (fun i => step_preserves_bound h_eval_split_def (cone_maps_preserves_bound _ (hz i)) hR') hζ hζ' s
  have t := dist_triangle4 (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (L.eval_at_point_integrated_degree_energy s ξ)) (finite_strict_complete_distance.lift_filter_from_submodule φ hφ (L.eval_at_point_integrated_degree_energy s ζ))
    (L'.eval_at_point_integrated_degree_energy s ζ') (L'.eval_at_point_integrated_degree_energy s index_map_x)
  rw [isometry_preserves_distance_integrated_degree_energy_3] at t
  have e₁ := (L.shift_is_nonexpansive_integrated_degree_energy_3 s ξ ζ).trans h_approx_close
  have e₂ := (L'.shift_is_nonexpansive_integrated_degree_energy_3 s ζ' index_map_x).trans ((dist_comm ζ' index_map_x).trans_le h_close_approx)
  have := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.2 r₁) h_eval_split_def.le
  linarith
end entropy_decomposition_determinant.probabilistic_independence_bounds
