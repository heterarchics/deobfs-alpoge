module
public import Proofs.witt_vector_scalar_property
public import Proofs.witt_vector_teichmuller
public import Proofs.tail_sum_minkowski
public import Proofs.inner_product_identities
public import Proofs.probabilistic_independence
public import Proofs.sum_map_equivariance
public import Proofs.place_type_minkowski
public import Proofs.normed_cone_structure

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space spectral_character_approximation.witt_vector_p_adic_framework
namespace diagonal_matrix_scalar_property
variable {p : ℕ} [Fact p.Prime]

theorem unit_det_implies {ρ : Type} [Fintype ρ] [DecidableEq ρ] {M : Matrix ρ ρ (witt_vector_over_Zp p)}
    (hM : IsUnit M.det) : matrix_linear_independent M := by
  have det_bound_divisibility : IsUnit ((WittVector.constantCoeff : witt_vector_over_Zp p →+* probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_3 p).mapMatrix M).det := by
    rw [← RingHom.map_det]; exact hM.map _
  have key := Matrix.linearIndependent_rows_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).2 det_bound_divisibility)
  unfold matrix_linear_independent
  convert key using 1
  funext α l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem diagonal_unit_entries {ρ : Type} [Fintype ρ] [DecidableEq ρ] {d : ρ → witt_vector_over_Zp p} (hd : ∀ r, IsUnit (d r)) :
    matrix_linear_independent (Matrix.diagonal d) :=
  unit_det_implies (by rw [Matrix.det_diagonal]; exact IsUnit.prod_univ_iff.mpr hd)

theorem congruent_one_mod_p_is_unit {v : witt_vector_over_Zp p} (boolean_component_weight : (p : witt_vector_over_Zp p) ∣ v - 1) : IsUnit v := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  obtain ⟨y, hy⟩ := boolean_component_weight
  have h0 : WittVector.constantCoeff (v - 1) = 0 := by
    rw [hy, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
  rw [map_sub, map_one, sub_eq_zero, WittVector.constantCoeff_apply] at h0
  rw [h0]; exact one_ne_zero

theorem monotone_decreasing_good_matrix_transvection_decomposition {n : ℕ} (f : Fin n → ℝ≥0) (m c : ℕ) : tag_of f (m + c) ≤ tag_of f m := by
  unfold tag_of
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : m + c ≤ (j : ℕ)
  · simp [h, show m ≤ (j : ℕ) by omega]
  · simp [h]

theorem transvection_as_row_update {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (s : witt_vector_over_Zp p) :
    Matrix.transvection x y s =
      (1 : Matrix ρ ρ (witt_vector_over_Zp p)).updateRow x (Pi.single x 1 + s • (Pi.single y 1 : ρ → witt_vector_over_Zp p)) := by
  refine Matrix.ext fun r l => ?_
  by_cases hr : r = x
  · subst hr
    by_cases hl : l = r
    · subst hl; simp [Matrix.transvection, hxy.symm]
    · by_cases hensel_lift_result : l = y
      · subst hensel_lift_result; simp [Matrix.transvection, hxy]
      · simp [Matrix.transvection, hl, hensel_lift_result, Ne.symm hl, Ne.symm hensel_lift_result]
  · simp [Matrix.transvection, hr, Ne.symm hr]

def diag_transvection_vector {ρ : Type} [DecidableEq ρ] (x y : ρ) (v : (witt_vector_over_Zp p)ˣ) : ρ → witt_vector_over_Zp p :=
  fun r => if r = x then (v : witt_vector_over_Zp p) else if r = y then ((v⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p) else 1

theorem diag_eq_product_of_transvections {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x y : ρ} (hxy : x ≠ y) (v : (witt_vector_over_Zp p)ˣ) :
    Matrix.diagonal (diag_transvection_vector x y v) = Matrix.transvection x y (v : witt_vector_over_Zp p) *
      (Matrix.transvection y x (-((v⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p)) * (Matrix.transvection x y (v : witt_vector_over_Zp p) *
        (Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1))))) := by
  rw [show Matrix.transvection x y (-1 : witt_vector_over_Zp p) * (Matrix.transvection y x 1 * Matrix.transvection x y (-1)) =
      Matrix.transvection x y (-1) * (Matrix.transvection y x 1 * (Matrix.transvection x y (-1) * 1)) by rw [mul_one]]
  have boolean_component_weight : (v : witt_vector_over_Zp p) * ((v⁻¹ : (witt_vector_over_Zp p)ˣ) : witt_vector_over_Zp p) = 1 := Units.mul_inv v
  refine Matrix.ext fun r l => ?_
  by_cases hrx : r = x
  · rw [hrx]
    simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
      Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, diag_transvection_vector, Matrix.diagonal_apply]
    by_cases rank_subset_le : l = x
    · rw [rank_subset_le]; simp [hxy.symm]
    · by_cases hensel_lift_result : l = y
      · rw [hensel_lift_result]; simp [hxy, boolean_component_weight]
      · simp [Ne.symm rank_subset_le, Ne.symm hensel_lift_result]
  · by_cases hhy : r = y
    · rw [hhy]
      simp only [Matrix.transvection_mul_apply_same, Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy,
        Matrix.transvection_mul_apply_of_ne _ _ _ _ hxy.symm, Matrix.one_apply, diag_transvection_vector, Matrix.diagonal_apply]
      by_cases rank_subset_le : l = x
      · rw [rank_subset_le]; simp [hxy.symm]
      · by_cases hensel_lift_result : l = y
        · rw [hensel_lift_result]; simp [hxy, hxy.symm]
        · simp [Ne.symm rank_subset_le, Ne.symm hensel_lift_result]
    · simp only [Matrix.transvection_mul_apply_of_ne _ _ _ _ hrx, Matrix.transvection_mul_apply_of_ne _ _ _ _ hhy,
        diag_transvection_vector, Matrix.diagonal_apply, Matrix.one_apply, hrx, hhy, ite_false]

end diagonal_matrix_scalar_property
end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.witt_vector_teichmuller_main_properties
