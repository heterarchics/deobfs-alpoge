module
public import Proofs.graded_nullstellensatz

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure

open MvPolynomial Matrix bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

private structure graded_matrix (c B : Type) [CommRing B] where
  row_at_label : ℕ
  sup_map_matrix : ℕ
  graded_matrix_2 : Fin row_at_label → ℤ
  graded_coeff_matrix : Fin sup_map_matrix → ℤ
  mat : Matrix (Fin row_at_label) (Fin sup_map_matrix) (MvPolynomial c B)
  isHomogeneous : matrix_is_weight_homogeneous graded_matrix_2 graded_coeff_matrix mat

namespace graded_matrix

variable {c B : Type} [CommRing B] {r : ℕ}
  {P : ℕ → ∀ a b : ℕ, (Fin a → ℤ) → (Fin b → ℤ) → Matrix (Fin a) (Fin b) (MvPolynomial c B) → Prop}
  (hP : ∀ j a b ta tb D, P j a b ta tb D → matrix_is_weight_homogeneous ta tb D)
  (reduce_polynomial_identity_to_S : ∀ j < r, ∀ a b ta tb D, P j a b ta tb D → ∃ n matrix_product_identity_with_ratios D', P (j + 1) b n tb matrix_product_identity_with_ratios D' ∧
    ∀ v, D *ᵥ v = 0 ↔ ∃ z, D' *ᵥ z = v)

include hP reduce_polynomial_identity_to_S in
private theorem exists_good_step (j : ℕ) (M : graded_matrix c B) :
    ∃ (n : ℕ) (matrix_product_identity_with_ratios : Fin n → ℤ) (D' : Matrix (Fin M.sup_map_matrix) (Fin n) (MvPolynomial c B)),
      matrix_is_weight_homogeneous M.graded_coeff_matrix matrix_product_identity_with_ratios D' ∧ M.mat * D' = 0 ∧
        (j < r → P j M.row_at_label M.sup_map_matrix M.graded_matrix_2 M.graded_coeff_matrix M.mat →
          P (j + 1) M.sup_map_matrix n M.graded_coeff_matrix matrix_product_identity_with_ratios D' ∧ ∀ v, M.mat *ᵥ v = 0 → ∃ z, D' *ᵥ z = v) := by
  by_cases h : j < r ∧ P j M.row_at_label M.sup_map_matrix M.graded_matrix_2 M.graded_coeff_matrix M.mat
  · obtain ⟨n, matrix_product_identity_with_ratios, D', hD', existence_of_differentiable_determinant_function⟩ := reduce_polynomial_identity_to_S j h.1 _ _ _ _ _ h.2
    refine ⟨n, matrix_product_identity_with_ratios, D', hP _ _ _ _ _ _ hD', ext_of_mulVec_single fun l => ?_,
      fun _ _ => ⟨hD', fun v => (existence_of_differentiable_determinant_function v).1⟩⟩
    rw [← mulVec_mulVec, (existence_of_differentiable_determinant_function _).2 ⟨_, rfl⟩, zero_mulVec]
  · exact ⟨0, Fin.elim0, 0, fun _ l => l.elim0, Matrix.ext fun _ l => l.elim0,
      fun hj h_coset_prop => (h ⟨hj, h_coset_prop⟩).elim⟩

private def next (j : ℕ) (M : graded_matrix c B) : graded_matrix c B where
  row_at_label := M.sup_map_matrix
  sup_map_matrix := (exists_good_step hP reduce_polynomial_identity_to_S j M).choose
  graded_matrix_2 := M.graded_coeff_matrix
  graded_coeff_matrix := (exists_good_step hP reduce_polynomial_identity_to_S j M).choose_spec.choose
  mat := (exists_good_step hP reduce_polynomial_identity_to_S j M).choose_spec.choose_spec.choose
  isHomogeneous := (exists_good_step hP reduce_polynomial_identity_to_S j M).choose_spec.choose_spec.choose_spec.1

private theorem next_step_properties (j : ℕ) (M : graded_matrix c B) :
    M.mat * (show Matrix (Fin M.sup_map_matrix) (Fin (next hP reduce_polynomial_identity_to_S j M).sup_map_matrix) (MvPolynomial c B) from
      (next hP reduce_polynomial_identity_to_S j M).mat) = 0 ∧
      (j < r → P j M.row_at_label M.sup_map_matrix M.graded_matrix_2 M.graded_coeff_matrix M.mat →
        P (j + 1) M.sup_map_matrix (next hP reduce_polynomial_identity_to_S j M).sup_map_matrix M.graded_coeff_matrix (next hP reduce_polynomial_identity_to_S j M).graded_coeff_matrix
          (next hP reduce_polynomial_identity_to_S j M).mat ∧
        ∀ v, M.mat *ᵥ v = 0 → ∃ z, (next hP reduce_polynomial_identity_to_S j M).mat *ᵥ z = v) :=
  (exists_good_step hP reduce_polynomial_identity_to_S j M).choose_spec.choose_spec.choose_spec.2

private def iterated_syzygy (M : graded_matrix c B) : ℕ → graded_matrix c B
  | 0 => M
  | j + 1 => next hP reduce_polynomial_identity_to_S j (iterated_syzygy M j)

private theorem iterated_kernel_preserves_property_iterated_kernel_chain (M : graded_matrix c B)
    (hM : P 0 M.row_at_label M.sup_map_matrix M.graded_matrix_2 M.graded_coeff_matrix M.mat) :
    ∀ j ≤ r, P j (iterated_syzygy hP reduce_polynomial_identity_to_S M j).row_at_label (iterated_syzygy hP reduce_polynomial_identity_to_S M j).sup_map_matrix
      (iterated_syzygy hP reduce_polynomial_identity_to_S M j).graded_matrix_2 (iterated_syzygy hP reduce_polynomial_identity_to_S M j).graded_coeff_matrix
      (iterated_syzygy hP reduce_polynomial_identity_to_S M j).mat
  | 0, _ => hM
  | j + 1, hj => ((next_step_properties hP reduce_polynomial_identity_to_S j _).2 hj (iterated_kernel_preserves_property_iterated_kernel_chain M hM j (by omega))).1

private def syzygy_sequence (M : graded_matrix c B) : graded_complex c B where
  rank j := (iterated_syzygy hP reduce_polynomial_identity_to_S M j).row_at_label
  twist j := (iterated_syzygy hP reduce_polynomial_identity_to_S M j).graded_matrix_2
  diff j := (iterated_syzygy hP reduce_polynomial_identity_to_S M j).mat
  homogeneous j := (iterated_syzygy hP reduce_polynomial_identity_to_S M j).isHomogeneous
  diff_mul_diff j := (next_step_properties hP reduce_polynomial_identity_to_S j _).1

end graded_matrix

open graded_matrix in
theorem main_theorem_18 : matrix_chain_existence := by
  intro c B _ r P hP reduce_polynomial_identity_to_S a b ta tb D hD
  let M : graded_matrix c B := ⟨a, b, ta, tb, D, hP 0 a b ta tb D hD⟩
  refine ⟨syzygy_sequence hP reduce_polynomial_identity_to_S M, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun j hj v ratio_le_sum_cross => ?_,
    iterated_kernel_preserves_property_iterated_kernel_chain hP reduce_polynomial_identity_to_S M hD⟩
  exact ((next_step_properties hP reduce_polynomial_identity_to_S j _).2 hj (iterated_kernel_preserves_property_iterated_kernel_chain hP reduce_polynomial_identity_to_S M hD j hj.le)).2 v ratio_le_sum_cross

end bounded_height_framework_2.gaussian_theta_transformations.uniform_filtration_lift_structure
