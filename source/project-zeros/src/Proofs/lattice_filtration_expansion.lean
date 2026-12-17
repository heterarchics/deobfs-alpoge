module

public import Proofs.cone_construction_norm
public import Proofs.expectation_collision_bound

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
open normed_smul_metric_space Finset

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.top_val = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev approximation_step_frobenius_approximation_convergence (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  step_submodule_probabilistic_independence_bounds_3 ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem injective_formula_lattice_element_bounds_and_evaluations_2 (h : Function.Injective (ν ∘ σ)) (s : K) :
    scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s = (ϑ • (canonical_cone_element hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).support_pair (s, 1)).translate_step (-(r * ϑ)) :=
  dite_eq_left h

omit [Fintype ι] in
theorem non_injective_zero (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s = 0 :=
  dite_eq_right h

omit [Fintype ι] in
theorem injective_formula_lattice_element_bounds_and_evaluations_3 (h : Function.Injective (ν ∘ σ)) :
    frame_squared_weight hM ν ϑ r z σ = ϑ ^ 2 * (canonical_cone_element hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).sup_value := dite_eq_left h

omit [Fintype ι] in
theorem collision_term_non_injective_zero (h : ¬ Function.Injective (ν ∘ σ)) : frame_squared_weight hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem expansion_lattice_element_bounds_and_evaluations (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    inner_product_form u (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) =
      -(r * ϑ) * u.step_mean + ϑ * inner_product_form u ((canonical_cone_element hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).support_pair (s, 1)) := by
  rw [injective_formula_lattice_element_bounds_and_evaluations_2 hM h, step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, inner_smul_right_normed_cone_structure]
  ring

omit [Fintype ι] in
theorem formula_lattice_element_bounds_and_evaluations (h : Function.Injective (ν ∘ σ)) (s : K) :
    (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s).step_mean = -(r * ϑ) + ϑ * ∑ v, val (approximation_step_frobenius_approximation_convergence ϑ r z σ v) := by
  have m : top_val (M.Sub Unit) = 1 := hM
  rw [injective_formula_lattice_element_bounds_and_evaluations_2 hM h, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, construction_value_is_sum, m]
  ring

omit [Fintype ι] in
theorem squared_expansion_lattice_element_bounds_and_evaluations (h : Function.Injective (ν ∘ σ)) (s : K) :
    norm_from_origin (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) ^ 2 =
      -(r * ϑ) * (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s).step_mean +
        ϑ * (-(r * ϑ) * ∑ v, val (approximation_step_frobenius_approximation_convergence ϑ r z σ v) +
          ϑ * norm_from_origin ((canonical_cone_element hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ)).support_pair (s, 1)) ^ 2) := by
  have m : top_val (M.Sub Unit) = 1 := hM
  rw [formula_lattice_element_bounds_and_evaluations hM h, ← norm_sq_eq_sq_norm (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s), injective_formula_lattice_element_bounds_and_evaluations_2 hM h, step_function_structure_entropy_decomposition_determinant.mean_shift_linearity,
    step_function_structure_entropy_decomposition_determinant.pairing_add_const_left, norm_sq_eq_sq_norm, norm_smul_nnreal, step_function_structure_entropy_decomposition_determinant.shift_mean_adds_constant, step_function_structure_entropy_decomposition_determinant.scalar_mul_mean_homogeneous, construction_value_is_sum, m]
  ring

omit [Fintype ι] in
theorem energy_bound_at_threshold (σ : Fin (2 * r) → ι) (s : K) : step_function_threshold_probabilistic_independence_bounds (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injective_formula_lattice_element_bounds_and_evaluations_2 hM h]
    rcases eq_or_ne ϑ 0 with rfl | h_threshold_pos
    · simpa using (zero_is_bounded_equidistribution_approximation le_rfl : step_function_threshold_probabilistic_independence_bounds (0 : M.F) 0)
    have h_eval_split_def : (0 : ℝ) < ϑ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 h_threshold_pos)
    refine ⟨?_, fun a ha => ?_⟩
    · rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, sub_self, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_threshold_pos, zero_div]
      exact construction_step_zero_is_top hM h _ s
    · rw [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply h_threshold_pos]
      refine construction_step_above_k_is_bot hM h _ s ?_
      rw [lt_div_iff₀ h_eval_split_def]
      push_cast
      linarith
  · rw [non_injective_zero hM h]
    exact zero_is_bounded_equidistribution_approximation (by positivity)

omit [Fintype ι] in
theorem norm_le_r_theta (σ : Fin (2 * r) → ι) (s : K) : norm_from_origin (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) ≤ r * ϑ :=
  bound_implies_norm_leq hM (by positivity) (energy_bound_at_threshold hM σ s)

omit [Fintype ι] in
theorem energy_variance_inequality (h : Function.Injective (ν ∘ σ)) (s : K) :
    norm_from_origin (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) ^ 2 + frame_squared_weight hM ν ϑ r z σ ≤
      -(r * ϑ) * (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s).step_mean +
        ϑ * ∑ v, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν (σ v))) := by
  have key := mul_le_mul_of_nonneg_left (norm_plus_value_bound hM h (approximation_step_frobenius_approximation_convergence ϑ r z σ) s)
    (sq_nonneg (ϑ : ℝ))
  simp only [Function.comp_apply] at key
  simp only [squared_expansion_lattice_element_bounds_and_evaluations hM h, injective_formula_lattice_element_bounds_and_evaluations_3 hM h, expansion_lattice_element_bounds_and_evaluations hM h, step_function_structure_entropy_decomposition_determinant.step_mean_eq_val, sum_add_distrib,
    ← mul_sum]
  nlinarith

omit [Fintype ι] in
theorem config_update_distance_bound (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z (Function.update σ v i) s) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  have d := dist_evals_bounded_by_two hM h' (approximation_step_frobenius_approximation_convergence ϑ r z (Function.update σ v i)) h (approximation_step_frobenius_approximation_convergence ϑ r z σ) v
    (fun w hw => by simp [approximation_step_frobenius_approximation_convergence, Function.update_of_ne hw]) s
  rw [injective_formula_lattice_element_bounds_and_evaluations_2 hM h', injective_formula_lattice_element_bounds_and_evaluations_2 hM h, step_function_structure_entropy_decomposition_determinant.dist_preserved_under_step_map, normed_smul_metric_space.dist_smul_nnreal]
  nlinarith [ϑ.2]

open Classical in
def option_condition (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem functional_update_difference_bound (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule U) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z (Function.update σ v i) s) -
                        inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule U) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * option_condition ν (Function.update σ v i) + r * ϑ * option_condition ν σ := by
  have bv (τ : Fin (2 * r) → ι) : (Function.Injective (ν ∘ τ) → option_condition ν τ = 0) ∧
      (¬ Function.Injective (ν ∘ τ) → option_condition ν τ = 1) :=
    ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
  have hn (τ : Fin (2 * r) → ι) := abs_le.1 ((evaluation_bounded_by_norm (L := M.Sub Unit) hM U _).trans
    (norm_le_r_theta (ν := ν) (ϑ := ϑ) (z := z) hM τ s))
  have hA := hn (Function.update σ v i)
  have hB := hn σ
  have h0 : (0 : ℝ) ≤ ϑ := ϑ.2
  by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    by_cases h : Function.Injective (ν ∘ σ)
  · have q := inner_mixed_difference_bound (step_function_structure_entropy_decomposition_determinant.of_submodule U) (0 : M.F) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z (Function.update σ v i) s)
      (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ s)
    have e := mul_le_mul (unit_norm_leq_one (L := M.Sub Unit) hM U)
      (config_update_distance_bound (ϑ := ϑ) (z := z) hM v i h h' s) dist_nonneg zero_le_one
    rw [zero_cone_shift_subtraction_properties, zero_cone_shift_subtraction_properties] at q
    change _ ≤ norm_from_origin (step_function_structure_entropy_decomposition_determinant.of_submodule U) * _ at q
    rw [(bv _).1 h', (bv _).1 h]
    linarith
  · rw [non_injective_zero hM h, inner_zero_right_normed_cone_structure_3, (bv _).1 h', (bv _).2 h]
    nlinarith
  · rw [non_injective_zero hM h', inner_zero_right_normed_cone_structure_3, (bv _).2 h', (bv _).1 h]
    nlinarith
  · rw [non_injective_zero hM h', non_injective_zero hM h, inner_zero_right_normed_cone_structure_3, (bv _).2 h', (bv _).2 h]
    nlinarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem expected_indicator_bound (hν : ultraproduct_transfer_framework ν π) : (𝔼 σ : Fin (2 * r) → ι, option_condition ν σ) ≤ 2 * r ^ 2 * π := by
  refine (expected_noninjective_indicator_bound hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem expected_difference_bound (hν : ultraproduct_transfer_framework ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (step_submodule_probabilistic_independence_bounds_3 ϑ r (z i) v)) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν i)))) ≤
        2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have first := expectation_invariant_under_update
    (fun σ => inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν (σ v)))) v
  simp only [approximation_step_frobenius_approximation_convergence, Function.update_self] at first
  rw [expect_sub_distrib, ← first, ← expect_sub_distrib]
  simp only [← expect_sub_distrib]
  have h0 : (0 : ℝ) ≤ r * ϑ := by positivity
  refine (expect_le_expect fun σ _ => expect_le_expect fun i _ =>
    functional_update_difference_bound hM v i (step_submodule_probabilistic_independence_bounds_3 ϑ r (z i) v) (ν i)).trans ?_
  simp only [expect_add_distrib, Fintype.expect_const, ← mul_expect, expectation_invariant_under_update (option_condition ν) v]
  nlinarith [mul_le_mul_of_nonneg_left (expected_indicator_bound (r := r) hν) h0]

def defect_at_b (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  norm_from_origin (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, inner_product_form (z i) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν i))) + frame_squared_weight hM ν ϑ r z σ

omit [Nonempty ι] in
theorem non_injective_energy_vanishes (h : ¬ Function.Injective (ν ∘ σ)) : defect_at_b hM ν ϑ r z σ = 0 := by
  simp [defect_at_b, non_injective_zero hM h, collision_term_non_injective_zero hM h, norm_zero_normed_cone_structure_3, inner_zero_right_normed_cone_structure_3]

theorem energy_upper_bound_by_sum (h_threshold_pos : 0 < ϑ) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    defect_at_b hM ν ϑ r z σ ≤
      ϑ * ∑ v, (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (approximation_step_frobenius_approximation_convergence ϑ r z σ v)) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν (σ v))) -
        𝔼 i, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (step_submodule_probabilistic_independence_bounds_3 ϑ r (z i) v)) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  · have key := energy_variance_inequality (ϑ := ϑ) (z := z) hM h 0
    have e : (𝔼 i, inner_product_form (z i) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν i))) =
        -(r * ϑ) * (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ 0).step_mean +
          ϑ * ∑ v, 𝔼 i, inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (step_submodule_probabilistic_independence_bounds_3 ϑ r (z i) v)) (scaled_frame_vector_probabilistic_independence_bounds_3 hM ν ϑ r z σ (ν i)) := by
      simp only [step_function_identity_lattice_element_bounds_and_evaluations (NNReal.coe_pos.2 h_threshold_pos) (hz _), formula_lattice_element_bounds_and_evaluations hM h, expect_add_distrib,
        Fintype.expect_const, ← mul_expect, expect_sum_comm]
      rfl
    rw [defect_at_b, e, sum_sub_distrib, mul_sub]
    linarith
  · rw [non_injective_energy_vanishes hM h]
    simp [non_injective_zero hM h, inner_zero_right_normed_cone_structure_3]

theorem expected_energy_upper_bound_lattice_element_bounds_and_evaluations (h_threshold_pos : 0 < ϑ) (hν : ultraproduct_transfer_framework ν π) (hz : ∀ i, step_function_periodic_bounded (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, defect_at_b hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => energy_upper_bound_by_sum hM h_threshold_pos hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => expected_difference_bound hM hν v) ϑ.2).trans_eq ?_
  simp
  ring

end entropy_decomposition_determinant.probabilistic_independence_bounds.lattice_element_bounds_and_evaluations
