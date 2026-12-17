module

public import Proofs.lattice_norm_decomposition
public import Proofs.collision_probability_bound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
open normed_smul_metric_space Finset

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.top_val = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev approximation_step_frobenius_approximation_convergence (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  step_submodule_probabilistic_independence_bounds_2 ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem scaled_frame_vector_injective_case (h : Function.Injective (ν ∘ σ)) (s : K) :
    scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s = (ϑ • (canonical_cone_element hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).ef (s, 1)).is_unit_translation (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem scaled_frame_vector_non_injective_vanishing (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem collision_term_injective_case (h : Function.Injective (ν ∘ σ)) : scaled_frame_scalar hM ν ϑ r z σ = ϑ ^ 2 * (canonical_cone_element hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).sup_value :=
  dite_eq_left h
omit [Fintype ι] in
theorem collision_term_non_injective_zero (h : ¬ Function.Injective (ν ∘ σ)) : scaled_frame_scalar hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem linear_form_update_injective (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    inner_product_form u (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) = -(r * ϑ) * u.step_mean + ϑ * inner_product_form u ((canonical_cone_element hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).ef (s, 1)) := by
  rw [scaled_frame_vector_injective_case hM h, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, bregman_smul_right, add_comm]

omit [Fintype ι] in
theorem first_component_expansion (h : Function.Injective (ν ∘ σ)) (s : K) :
    (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s).step_mean = -(r * ϑ) + ϑ * ∑ v, val (approximation_step_frobenius_approximation_convergence ϑ r z σ v) := by
  have : top_val (M.Sub Unit) = 1 := hM
  rw [scaled_frame_vector_injective_case hM h, step_function_structure_entropy_decomposition_determinant.mass_add_const, step_function_structure_entropy_decomposition_determinant.mass_smul, norm_eq_sum_val, this, mul_one, add_comm]

omit [Fintype ι] in
theorem squared_norm_expansion_lattice_element_bounds_and_evaluations (h : Function.Injective (ν ∘ σ)) (s : K) : poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s).step_mean +
      ϑ * (-(r * ϑ) * ∑ v, val (approximation_step_frobenius_approximation_convergence ϑ r z σ v) + ϑ * poly_resultant ((canonical_cone_element hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).ef (s, 1)) ^ 2) := by
  rw [← dist_self_eq_norm_sq, linear_form_update_injective hM h, dist_symm_normed_cone_structure, linear_form_update_injective hM h, norm_eq_sum_val, dist_self_eq_norm_sq]

omit [Fintype ι] in
theorem norm_bound_predicate (σ : Fin (2 * r) → ι) (s : K) : step_function_bounded_support_probabilistic_independence_bounds (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [scaled_frame_vector_non_injective_vanishing hM h]
    exact zero_in_ball (by positivity)
  rw [scaled_frame_vector_injective_case hM h]
  rcases eq_or_ne ϑ 0 with rfl | h_threshold_pos
  · simpa [normed_smul_metric_space.zero_smul'] using zero_in_ball (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div h_threshold_pos, sub_self, zero_div, step_zero_is_top]
  · rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_step_div h_threshold_pos, step_above_k_is_bot]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem norm_le_r_theta (σ : Fin (2 * r) → ι) (s : K) : poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) ≤ r * ϑ :=
  ball_norm_bound hM (by positivity) (norm_bound_predicate hM σ s)

omit [Fintype ι] in
theorem squared_norm_plus_collision_bound (h : Function.Injective (ν ∘ σ)) (s : K) :
    poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) ^ 2 + scaled_frame_scalar hM ν ϑ r z σ ≤ -(r * ϑ) * (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s).step_mean +
      ϑ * ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (norm_sq_plus_val_bound hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [squared_norm_expansion_lattice_element_bounds_and_evaluations hM h, collision_term_injective_case hM h, linear_form_update_injective hM h, step_function_structure_entropy_decomposition_determinant.mass_of_L_eq_val, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem update_distance_bound_lattice_element_bounds_and_evaluations (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z (Function.update σ v i) s) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [scaled_frame_vector_injective_case hM h, scaled_frame_vector_injective_case hM h', step_function_structure_entropy_decomposition_determinant.shift_preserves_distance_orthogonal_pair_lattice_steps, normed_smul_metric_space.ultrametric_quotient_smul_dist, mul_comm]
  refine mul_le_mul_of_nonneg_right (eval_close_when_agree_except_one hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [approximation_step_frobenius_approximation_convergence, Function.update_of_ne hw]

open Classical in
def option_condition (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem linear_form_update_bound (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z (Function.update σ v i) s) - inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule U) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * option_condition ν (Function.update σ v i) + r * ϑ * option_condition ν σ := by
  have hm : top_val (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((evaluation_bounded_by_norm hm U _).trans (norm_le_r_theta hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((evaluation_bounded_by_norm hm U _).trans
    (norm_le_r_theta hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [option_condition, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (bregman_one_sided_lipschitz _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (weight_valuation_le_one hm U)).trans
      (update_distance_bound_lattice_element_bounds_and_evaluations hM v i h h' s))
  · rw [scaled_frame_vector_non_injective_vanishing hM h', inner_zero_left_normed_cone_structure_2]; linarith
  · rw [scaled_frame_vector_non_injective_vanishing hM h, inner_zero_left_normed_cone_structure_2]; linarith
  · rw [scaled_frame_vector_non_injective_vanishing hM h, scaled_frame_vector_non_injective_vanishing hM h', inner_zero_left_normed_cone_structure_2]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem expected_indicator_bound (hν : ultraproduct_transfer_framework ν π) : (𝔼 σ : Fin (2 * r) → ι, option_condition ν σ) ≤ 2 * r ^ 2 * π := by
  refine (injective_composition_bound hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem expected_deviation_bound (hν : ultraproduct_transfer_framework ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (step_submodule_probabilistic_independence_bounds_2 ϑ r (z i) v)) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (step_submodule_probabilistic_independence_bounds_2 ϑ r (z i) v)) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z (Function.update σ v i) (ν i)) -
        inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (step_submodule_probabilistic_independence_bounds_2 ϑ r (z i) v)) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * option_condition ν (Function.update σ v i) + r * ϑ * option_condition ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => linear_form_update_bound hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expectation_update_swap (option_condition ν) v] at step
  rw [expect_sub_distrib, ← expectation_update_swap _ v]
  simp only [approximation_step_frobenius_approximation_convergence, Function.update_self]
  have := mul_le_mul_of_nonneg_left (expected_indicator_bound (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def defect_at_b (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  poly_resultant (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, inner_product_form (z i) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν i))) + scaled_frame_scalar hM ν ϑ r z σ

omit [Nonempty ι] in
theorem energy_non_injective_zero (h : ¬ Function.Injective (ν ∘ σ)) : defect_at_b hM ν ϑ r z σ = 0 := by
  simp [defect_at_b, scaled_frame_vector_non_injective_vanishing hM h, collision_term_non_injective_zero hM h, inner_zero_left_normed_cone_structure_2, norm_zero_normed_cone_structure_2]

theorem energy_upper_bound_lattice_element_bounds_and_evaluations (h_threshold_pos : 0 < ϑ) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    defect_at_b hM ν ϑ r z σ ≤ ϑ * ∑ v, (inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (step_submodule_probabilistic_independence_bounds_2 ϑ r (z i) v)) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [energy_non_injective_zero hM h, scaled_frame_vector_non_injective_vanishing hM h, inner_zero_left_normed_cone_structure_2]
  have key := squared_norm_plus_collision_bound hM (ϑ := ϑ) (z := z) h 0
  have digit_weight : ∀ i, inner_product_form (z i) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ 0).step_mean +
      ϑ * ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (step_submodule_probabilistic_independence_bounds_2 ϑ r (z i) v)) (scaled_frame_vector_probabilistic_independence_bounds_2 hM ν ϑ r z σ (ν i)) := fun i => by
    rw [evaluation_step_decomposition h_threshold_pos (hz i), first_component_expansion hM h, first_component_expansion hM h]
    rfl
  simp only [defect_at_b, digit_weight, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem expected_value_bound_lattice_element_bounds_and_evaluations (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, defect_at_b hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => energy_upper_bound_lattice_element_bounds_and_evaluations hM h_threshold_pos hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => expected_deviation_bound hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
