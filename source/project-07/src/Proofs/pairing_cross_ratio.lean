module
public import Proofs.derivation_height_basis

@[expose] public section

noncomputable section
namespace bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.pairing_determinant_cross_ratio
open valuation_height_bounds_4.heights_valuations_kahler

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : witt_polynomial_data k K} {M : Type} [DecidableEq M]
  (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M)) (j : 𝓑.witt_polynomial_data_index_type ↪ M)

theorem pd_x_same_index (i : M) (u : K) : P.pd (.inr i) (P.x (.inr i) u) = P.x (.inr i) (𝓑.D u) := by
  rw [P.pd_diagonal, if_pos rfl]

theorem pd_x_diff_index {i l : M} (h : l ≠ i) (u : K) : P.pd (.inr i) (P.x (.inr l) u) = 0 := by
  rw [P.pd_diagonal, if_neg (by simpa [eq_comm] using h)]

theorem pd_x_diff_t {i l : M} (h : l ≠ i) : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) = 1 := by
  rw [map_sub, pd_x_same_index, pd_x_diff_index P h, 𝓑.det_t_eq_one, map_one, sub_zero]

theorem pd_inr_off_range_zero {i : M} (hi : i ∉ Set.range j) (a b : 𝓑.witt_polynomial_data_index_type) : P.pd (.inr i) (matrix_entry_inverse P j a b) = 0 := by
  classical
  set A : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type P.L := Matrix.of fun b' c => one_point_coords P (.inr (j c)) b' with ha_def_2
  have hA : ∀ b' c, P.pd (.inr i) (A b' c) = 0 := fun b' c =>
    pd_x_diff_index P (fun h => hi ⟨c, h⟩) _
  show P.pd (.inr i) (A⁻¹ a b) = 0
  by_cases det_bound_divisibility : IsUnit A.det
  · set hensel_lift_main : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type P.L := Matrix.of fun a b => P.pd (.inr i) (A⁻¹ a b)
    have hDA : hensel_lift_main * A = 0 := by
      ext a c
      have h1 := congrArg (P.pd (.inr i)) (congrFun (congrFun (Matrix.nonsing_inv_mul A det_bound_divisibility) a) c)
      rw [Matrix.mul_apply, map_sum] at h1
      have h2 : P.pd (.inr i) ((1 : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type P.L) a c) = 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [h2] at h1
      simp only [Derivation.leibniz, hA, smul_eq_mul, mul_zero, zero_add] at h1
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h1]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have hD : hensel_lift_main = 0 := by
      rw [← Matrix.mul_one hensel_lift_main, ← Matrix.mul_nonsing_inv A det_bound_divisibility, ← Matrix.mul_assoc, hDA, Matrix.zero_mul]
    exact congrFun (congrFun hD a) b
  · rw [Matrix.nonsing_inv_apply_not_isUnit A det_bound_divisibility]
    simp

theorem pd_inr_of_not_in_range_neq_zero {i l : M} (hi : i ∉ Set.range j) (h : l ≠ i) (a : 𝓑.witt_polynomial_data_index_type) :
    P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a l) = 0 := by
  simp only [matrix_vector_product_heights_valuations_kahler, map_sum, Derivation.leibniz, pd_inr_off_range_zero P j hi, one_point_coords, pd_x_diff_index P h, smul_zero, add_zero,
    Finset.sum_const_zero]

theorem pd_inr_diagonal_expansion {i : M} (hi : i ∉ Set.range j) (a : 𝓑.witt_polynomial_data_index_type) :
    P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a i) = ∑ b, matrix_entry_inverse P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)) := by
  simp only [matrix_vector_product_heights_valuations_kahler, map_sum, Derivation.leibniz, pd_inr_off_range_zero P j hi, one_point_coords, pd_x_same_index, smul_eq_mul, mul_zero,
    add_zero]

theorem ratio_formula_two_index {o i : M} (a₀ a₁ : 𝓑.witt_polynomial_data_index_type) (hi : i ∉ Set.range j) (fiber_card_bound_2 : o ≠ i)
    (h_coeff_zero_4 : matrix_vector_product_heights_valuations_kahler P j a₀ i ≠ 0) (h_applied_4 : matrix_vector_product_heights_valuations_kahler P j a₀ o ≠ 0) (h_bound_16 : matrix_vector_product_heights_valuations_kahler P j a₁ o ≠ 0) :
    valuation_height_bounds_4.heights_valuations_kahler.ratio_mod_p P j o a₀ a₁ i = matrix_vector_product_heights_valuations_kahler P j a₀ o / matrix_vector_product_heights_valuations_kahler P j a₁ o *
      (matrix_vector_product_heights_valuations_kahler P j a₀ i * P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₁ i) -
        matrix_vector_product_heights_valuations_kahler P j a₁ i * P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₀ i)) / matrix_vector_product_heights_valuations_kahler P j a₀ i ^ 3 := by
  have hr : ratio_def P j o a₀ a₁ i =
      matrix_vector_product_heights_valuations_kahler P j a₀ o / matrix_vector_product_heights_valuations_kahler P j a₁ o * (matrix_vector_product_heights_valuations_kahler P j a₁ i / matrix_vector_product_heights_valuations_kahler P j a₀ i) := by
    unfold ratio_def
    field_simp
  have hc : P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₀ o / matrix_vector_product_heights_valuations_kahler P j a₁ o) = 0 := by
    rw [Derivation.leibniz_div, pd_inr_of_not_in_range_neq_zero P j hi fiber_card_bound_2, pd_inr_of_not_in_range_neq_zero P j hi fiber_card_bound_2]
    simp
  unfold valuation_height_bounds_4.heights_valuations_kahler.ratio_mod_p
  rw [hr, Derivation.leibniz, hc, smul_zero, add_zero, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  field_simp

end bounded_height_framework.valuation_transcendence_main.derivation_height_bounds_2.pairing_determinant_cross_ratio
