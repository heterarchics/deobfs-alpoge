import Proofs.matrix_lattice_reduction

namespace bounded_height_framework_2.witt_vector_valuation_filtration
open bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.field_jacobian_criterion_main NumberField Module
open diophantine_approximation_height_bounds (ht)

private theorem field_quantity_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ height_bound_constant_def F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ normalized_log_discriminant_algebraic_number_theory_minkowski F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold height_bound_constant_def
  positivity

private theorem vector_height_nonneg {F : Type} [Field F] [NumberField F] {γ : Type} [Fintype γ]
    (c : γ → F) : 0 ≤ conductor_sum c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold conductor_sum
  linarith

private theorem lower_bound_cubic_witt_vector_valuation_filtration_3 (b : ℕ) : 100 * (b + 1) ^ 3 ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 b := by
  have h1 : (b + 1) ^ 3 ≤ (b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h2 : 100 ≤ (b + 2) ^ 97 :=
    calc 100 ≤ 2 ^ 97 := by norm_num
      _ ≤ (b + 2) ^ 97 := Nat.pow_le_pow_left (by omega) 97
  calc 100 * (b + 1) ^ 3 ≤ (b + 2) ^ 97 * (b + 2) ^ 3 := Nat.mul_le_mul h2 h1
    _ = tower_growth_function_number_field_approximation_and_witt_vectors 0 b := by simp only [tower_growth_function_number_field_approximation_and_witt_vectors]; ring

private theorem upper_bound_by_witt_vector_valuation_filtration_3 (hF : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) (b : ℕ) : tower_growth_function_number_field_approximation_and_witt_vectors 0 b ≤ step_three 0 2 b := by
  have h := ((hF 0).2.2 (tower_growth_function_number_field_approximation_and_witt_vectors 0) (hF 0).1).1 1 (9 ^ 2) b b (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  exact h

private theorem lower_bound_K_W_g (hF : growth_hierarchy_axioms_number_field_approximation_and_witt_vectors) {K W g : ℕ} (hK : K ≤ W) (hW : W ≤ g) :
    100 * (K + 1) * (W + 1) ^ 2 ≤ step_three 0 2 g := by
  have hK' : K + 1 ≤ g + 1 := by omega
  have hW' : (W + 1) ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc 100 * (K + 1) * (W + 1) ^ 2 ≤ 100 * (g + 1) * (g + 1) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 100 hK') hW'
    _ = 100 * (g + 1) ^ 3 := by ring
    _ ≤ tower_growth_function_number_field_approximation_and_witt_vectors 0 g := lower_bound_cubic_witt_vector_valuation_filtration_3 g
    _ ≤ step_three 0 2 g := upper_bound_by_witt_vector_valuation_filtration_3 hF g

theorem main_result_growth_to_height : impl_hypothesis_to_witt_vector_valuation_filtration_3_3 := by
  intro hF F _ _ K W g γ _ c J hK hW left_kernel_of_one_minus_eps
  have hN : ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) ≤ (step_three 0 2 g : ℝ) := by
    exact_mod_cast lower_bound_K_W_g hF hK hW
  have he := field_quantity_nonneg F
  have hh := vector_height_nonneg c
  have hL : (0 : ℝ) ≤ (step_three 0 2 g : ℝ) := Nat.cast_nonneg _
  calc ((100 * (K + 1) * (W + 1) ^ 2 : ℕ) : ℝ) * height_bound_constant_def F
      ≤ (step_three 0 2 g : ℝ) * height_bound_constant_def F := mul_le_mul_of_nonneg_right hN he
    _ ≤ (step_three 0 2 g : ℝ) * (conductor_sum c + height_bound_constant_def F) :=
        mul_le_mul_of_nonneg_left (by linarith) hL
    _ ≤ J := left_kernel_of_one_minus_eps

end bounded_height_framework_2.witt_vector_valuation_filtration
