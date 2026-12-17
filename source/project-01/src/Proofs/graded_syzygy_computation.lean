module
public import Proofs.graded_complex_homotopy

public section

noncomputable section

universe u

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open MvPolynomial

private structure graded_matrix (ι B : Type u) [CommRing B] where
  row_at_label : ℕ
  sup_map_matrix : ℕ
  graded_matrix_2 : Fin row_at_label → ℤ
  graded_coeff_matrix : Fin sup_map_matrix → ℤ
  mat : Matrix (Fin row_at_label) (Fin sup_map_matrix) (MvPolynomial ι B)
  isHomogeneous : ∀ k l, mat k l ≠ 0 →
    ∃ n : ℕ, (n : ℤ) = graded_coeff_matrix l - graded_matrix_2 k ∧ (mat k l).IsHomogeneous n

namespace graded_matrix

variable {ι B : Type u} [Fintype ι] [CommRing B] [IsNoetherianRing B]

private def nullity_number (hS : graded_matrix_kernel_factorization.{u}) (M : graded_matrix ι B) : ℕ :=
  (hS ι B M.row_at_label M.sup_map_matrix M.mat M.graded_matrix_2 M.graded_coeff_matrix M.isHomogeneous).choose

private theorem kernel_matrix_existence_graded_syzygy_computation (hS : graded_matrix_kernel_factorization.{u}) (M : graded_matrix ι B) :
    ∃ (matrix_product_identity_with_ratios : Fin (M.nullity_number hS) → ℤ) (D' : Matrix (Fin M.sup_map_matrix) (Fin (M.nullity_number hS)) _),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = matrix_product_identity_with_ratios l - M.graded_coeff_matrix k ∧ (D' k l).IsHomogeneous n) ∧
      M.mat * D' = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, D'.mulVec u = v :=
  (hS ι B M.row_at_label M.sup_map_matrix M.mat M.graded_matrix_2 M.graded_coeff_matrix M.isHomogeneous).choose_spec

private def kernel_column_gradings (hS : graded_matrix_kernel_factorization.{u}) (M : graded_matrix ι B) :
    Fin (M.nullity_number hS) → ℤ :=
  (M.kernel_matrix_existence_graded_syzygy_computation hS).choose

private def kernel_matrix (hS : graded_matrix_kernel_factorization.{u}) (M : graded_matrix ι B) :
    Matrix (Fin M.sup_map_matrix) (Fin (M.nullity_number hS)) (MvPolynomial ι B) :=
  (M.kernel_matrix_existence_graded_syzygy_computation hS).choose_spec.choose

private theorem kernel_matrix_properties (hS : graded_matrix_kernel_factorization.{u}) (M : graded_matrix ι B) :
    (∀ k l, M.kernel_matrix hS k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = M.kernel_column_gradings hS l - M.graded_coeff_matrix k ∧
      (M.kernel_matrix hS k l).IsHomogeneous n) ∧
    M.mat * M.kernel_matrix hS = 0 ∧ ∀ v, M.mat.mulVec v = 0 → ∃ u, (M.kernel_matrix hS).mulVec u = v :=
  (M.kernel_matrix_existence_graded_syzygy_computation hS).choose_spec.choose_spec

private def syzygy_step (hS : graded_matrix_kernel_factorization.{u}) (M : graded_matrix ι B) :
    graded_matrix ι B where
  row_at_label := M.sup_map_matrix
  sup_map_matrix := M.nullity_number hS
  graded_matrix_2 := M.graded_coeff_matrix
  graded_coeff_matrix := M.kernel_column_gradings hS
  mat := M.kernel_matrix hS
  isHomogeneous := (M.kernel_matrix_properties hS).1

private def iterated_syzygy (hS : graded_matrix_kernel_factorization.{u}) (M : graded_matrix ι B) :
    ℕ → graded_matrix ι B
  | 0 => M
  | j + 1 => (M.iterated_syzygy hS j).syzygy_step hS

private def syzygy_sequence (hS : graded_matrix_kernel_factorization.{u}) (M : graded_matrix ι B) :
    graded_complex ι B where
  rank j := (M.iterated_syzygy hS j).row_at_label
  twist j := (M.iterated_syzygy hS j).graded_matrix_2
  diff j := (M.iterated_syzygy hS j).mat
  homogeneous j := (M.iterated_syzygy hS j).isHomogeneous
  diff_mul_diff j := ((M.iterated_syzygy hS j).kernel_matrix_properties hS).2.1

end graded_matrix

theorem main_existence_result_graded_flatness_complex : conjecture_kernel_to_complex.{u} := by
  intro hS ι B _ _ _ a b D ta tb hD
  let M : graded_matrix ι B := ⟨a, b, ta, tb, D, hD⟩
  refine ⟨M.syzygy_sequence hS, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro j _ _ _ v _ ratio_le_sum_cross
  exact ((M.iterated_syzygy hS j).kernel_matrix_properties hS).2.2 v ratio_le_sum_cross

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
