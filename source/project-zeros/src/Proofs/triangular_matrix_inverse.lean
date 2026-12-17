module
public import Proofs.taylor_expansion_coefficients
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace spectral_character_approximation.Filter.fiber_chart_growth

def triangular_matrix_product (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := reversal_or_binomial_matrix (R := ℝ) r v * scaled_power_matrix r v

def no_bad_pair_up_to_r (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ :=
  fun k l => (triangular_matrix_product r v)⁻¹ (Fin.castLE h k) (Fin.castLE h l)

theorem is_block_triangular (r : ℕ) (v : Fin 3) : Matrix.BlockTriangular (triangular_matrix_product r v) OrderDual.toDual :=
  fun _ _ hij => strict_upper_triangular_vanishes r v (OrderDual.toDual_lt_toDual.1 hij)

theorem det_is_unit_gaussian_sum_quadratic_forms (r : ℕ) (v : Fin 3) : IsUnit (triangular_matrix_product r v).det := by
  rw [Matrix.det_of_isLowerTriangular _ (is_block_triangular r v)]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
  rw [show triangular_matrix_product r v l l = sd r v l from diagonal_entry_equals_sd r v l]
  exact (lt_of_lt_of_le (by positivity) (sd_lower_bound r v l)).ne'

theorem inverse_submatrix_upper_zero (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) {k l : Fin (i + 1)} (exists_compatible_beta : k < l) :
    no_bad_pair_up_to_r r v h k l = 0 := by
  have h_le_smul_symm := is_block_triangular r v
  haveI := (triangular_matrix_product r v).invertibleOfIsUnitDet (det_is_unit_gaussian_sum_quadratic_forms r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_le_smul_symm
  exact hinv (OrderDual.toDual_lt_toDual.2 ((Fin.castLE_lt_castLE_iff h).2 exists_compatible_beta))

theorem inverse_submatrix_diagonal_entry (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (l : Fin (i + 1)) :
    no_bad_pair_up_to_r r v h l l = 1 / sd r v (Fin.castLE h l) := by
  have h_le_smul_symm := is_block_triangular r v
  haveI := (triangular_matrix_product r v).invertibleOfIsUnitDet (det_is_unit_gaussian_sum_quadratic_forms r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_le_smul_symm
  set j := Fin.castLE h l
  have hmul : (triangular_matrix_product r v)⁻¹ * triangular_matrix_product r v = 1 := Matrix.nonsing_inv_mul _ (det_is_unit_gaussian_sum_quadratic_forms r v)
  have h1 := congrFun (congrFun hmul j) j
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.one_apply_eq] at h1
  · have h2 : triangular_matrix_product r v j j = sd r v j := diagonal_entry_equals_sd r v j
    rw [h2] at h1
    exact eq_one_div_of_mul_eq_one_left h1
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [show triangular_matrix_product r v b j = 0 from strict_upper_triangular_vanishes r v hlt, mul_zero]
    · rw [hinv (OrderDual.toDual_lt_toDual.2 hgt), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem inverse_submatrix_matvec_identity (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (y : Fin (r + 1) → ℝ)
    (k : Fin (i + 1)) :
    (no_bad_pair_up_to_r r v h *ᵥ fun l => apply_transform v y (Fin.castLE h l)) k = ((scaled_power_matrix r v)⁻¹ *ᵥ y) (Fin.castLE h k) := by
  have h_le_smul_symm := is_block_triangular r v
  haveI := (triangular_matrix_product r v).invertibleOfIsUnitDet (det_is_unit_gaussian_sum_quadratic_forms r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular h_le_smul_symm
  have h_key_result_3 : scaled_power_matrix r v * (scaled_power_matrix r v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (matrix_is_invertible r v)
  have e : triangular_matrix_product r v *ᵥ ((scaled_power_matrix r v)⁻¹ *ᵥ y) = apply_transform v y := by
    rw [Matrix.mulVec_mulVec, triangular_matrix_product, mul_assoc, h_key_result_3, mul_one]
    rfl
  have e2 : (triangular_matrix_product r v)⁻¹ *ᵥ apply_transform v y = (scaled_power_matrix r v)⁻¹ *ᵥ y := by
    rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (det_is_unit_gaussian_sum_quadratic_forms r v), Matrix.one_mulVec]
  rw [← e2]
  simp only [Matrix.mulVec, dotProduct, no_bad_pair_up_to_r]
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have hlt : Fin.castLE h k < j := by
      by_contra hc
      push_neg at hc
      have hj' : (j : ℕ) < i + 1 := by
        have := Fin.le_def.1 hc
        simp only [Fin.coe_castLE] at this
        omega
      exact hj ⟨⟨j, hj'⟩, Fin.ext rfl⟩
    rw [hinv (OrderDual.toDual_lt_toDual.2 hlt), zero_mul]
  · intro m
    rfl

theorem integer_to_real_cast_commutes {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → ℤ) (l : Fin (r + 1)) :
    ((apply_transform v Z l : ℤ) : ℝ) = apply_transform v (fun j => (Z j : ℝ)) l := by
  simp only [apply_transform, Matrix.mulVec, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases hnd : Q_to_B v with _ | t <;> simp [reversal_or_binomial_matrix, hnd, binomial_matrix_sieve_constructions]

end spectral_character_approximation.Filter.fiber_chart_growth
