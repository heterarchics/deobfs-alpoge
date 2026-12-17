import Proofs.fiber_degree_bound_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

namespace quadratic_form_identities

variable {n : ℕ}

def bilinear_form_double_sum_kernel (κ : ℝ) (a b : Bool × Fin n → ℝ≥0) : ℝ :=
  ∑ x, ∑ y, (a x : ℝ) * inner_product_of_Z_up Bool n κ x y * b y

def indicator_function_bilinear_form_swap_decomposition (q : Bool × Fin n) : Bool × Fin n → ℝ≥0 := fun x => if x = q then 1 else 0

theorem bilinear_form_add_left_bilinear_form_indicator_decomposition (κ : ℝ) (a a' b : Bool × Fin n → ℝ≥0) :
    bilinear_form_double_sum_kernel κ (a + a') b = bilinear_form_double_sum_kernel κ a b + bilinear_form_double_sum_kernel κ a' b := by
  simp only [bilinear_form_double_sum_kernel, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem bilinear_form_add_right_bilinear_form_swap_decomposition (κ : ℝ) (a b b' : Bool × Fin n → ℝ≥0) :
    bilinear_form_double_sum_kernel κ a (b + b') = bilinear_form_double_sum_kernel κ a b + bilinear_form_double_sum_kernel κ a b' := by
  simp only [bilinear_form_double_sum_kernel, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem bilinear_form_indicator_kernel_identity (κ : ℝ) (q r : Bool × Fin n) :
    bilinear_form_double_sum_kernel κ (indicator_function_bilinear_form_swap_decomposition q) (indicator_function_bilinear_form_swap_decomposition r) = inner_product_of_Z_up Bool n κ q r := by
  simp only [bilinear_form_double_sum_kernel, indicator_function_bilinear_form_swap_decomposition, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem indicator_function_zero_index_identity (h : 0 < n) : indicator_pair_function (⟨0, h⟩ : Fin n) = indicator_function_bilinear_form_swap_decomposition (false, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [indicator_pair_function, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff]

theorem successor_succ_eq_two_indicators {k : ℕ} (h : k + 1 < n) :
    indicator_pair_function (⟨k + 1, h⟩ : Fin n) = indicator_function_bilinear_form_swap_decomposition (false, ⟨k + 1, h⟩) + indicator_function_bilinear_form_swap_decomposition (true, ⟨k, by omega⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [indicator_pair_function, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff]

theorem two_indicator_sum_at_zero_index (h : 0 < n) :
    two_weight_function (⟨0, h⟩ : Fin n) = indicator_function_bilinear_form_swap_decomposition (false, ⟨0, h⟩) + indicator_function_bilinear_form_swap_decomposition (true, ⟨0, h⟩) := by
  funext ⟨b, i⟩
  cases b <;> simp [two_weight_function, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff]

theorem pairing_succ_eq_four_indicators {k : ℕ} (h : k + 1 < n) :
    two_weight_function (⟨k + 1, h⟩ : Fin n) = (indicator_function_bilinear_form_swap_decomposition (false, ⟨k + 1, h⟩) + indicator_function_bilinear_form_swap_decomposition (true, ⟨k + 1, h⟩)) +
      (indicator_function_bilinear_form_swap_decomposition (false, ⟨k, by omega⟩) + indicator_function_bilinear_form_swap_decomposition (true, ⟨k, by omega⟩)) := by
  funext ⟨b, i⟩
  cases b <;> simp [two_weight_function, indicator_function_bilinear_form_swap_decomposition, Fin.ext_iff]

end quadratic_form_identities

open quadratic_form_identities in
theorem quadratic_form_identities_main : quadratic_form_identities := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j one_point_weighted_sum_probabilistic_independence_bounds hw
  have key : ∀ a b, fin_sum_inclusion (ξ Z w a) (ξ Z w b) = bilinear_form_double_sum_kernel κ a b := fun a b => hξ.gram Z w a b one_point_weighted_sum_probabilistic_independence_bounds hw
  rw [← norm_sq_eq_sq_norm, key, key, key]
  obtain ⟨j, hj⟩ := j
  cases j with
  | zero =>
    rw [indicator_function_zero_index_identity hj, two_indicator_sum_at_zero_index hj]
    simp only [bilinear_form_add_left_bilinear_form_indicator_decomposition, bilinear_form_add_right_bilinear_form_swap_decomposition, bilinear_form_indicator_kernel_identity]
    simp [inner_product_of_Z_up]
    exact ⟨by ring, by ring⟩
  | succ k =>
    rw [successor_succ_eq_two_indicators hj, pairing_succ_eq_four_indicators hj]
    simp only [bilinear_form_add_left_bilinear_form_indicator_decomposition, bilinear_form_add_right_bilinear_form_swap_decomposition, bilinear_form_indicator_kernel_identity]
    simp [inner_product_of_Z_up]
    exact ⟨by ring, by ring, by ring⟩

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
