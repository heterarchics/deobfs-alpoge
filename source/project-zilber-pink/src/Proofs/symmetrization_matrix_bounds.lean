import Mathlib
import Proofs.symmetric_matrix_foundation

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses.symmetrization_bounds
open Matrix

variable {g : ℕ}

lemma sym_is_symmetric_symmetrization_bounds (v : upper_triangle_function g) : (sym v).IsSymm := by
  ext i j
  simp only [sym, transpose_apply, of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [dite_eq_right (not_le.mpr h), dite_eq_left h.le]
  · rfl
  · rw [dite_eq_left h.le, dite_eq_right (not_le.mpr h)]

lemma sym_additive (v w : upper_triangle_function g) : sym (v + w) = sym v + sym w := by
  ext i j
  simp only [sym, of_apply, Matrix.add_apply, Pi.add_apply]
  split_ifs <;> rfl

lemma sym_smul_x (c : ℂ) (v : upper_triangle_function g) : sym (c • v) = c • sym v := by
  ext i j
  simp only [sym, of_apply, Matrix.smul_apply, Pi.smul_apply]
  split_ifs <;> rfl

lemma sym_zero_x : sym (0 : upper_triangle_function g) = 0 := by
  ext i j
  simp only [sym, of_apply, Pi.zero_apply, Matrix.zero_apply]
  split_ifs <;> rfl

lemma sym_entry_norm_bound (w : upper_triangle_function g) (i j : Fin g) : ‖sym w i j‖ ≤ ‖w‖ := by
  simp only [sym, of_apply]
  split_ifs <;> exact norm_le_pi_norm w _

lemma dot_product_norm_bound_symmetrization_bounds (x y : Fin g → ℂ) : ‖x ⬝ᵥ y‖ ≤ g * (‖x‖ * ‖y‖) :=
  calc ‖x ⬝ᵥ y‖ = ‖∑ i, x i * y i‖ := rfl
    _ ≤ ∑ i, ‖x i * y i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin g, ‖x‖ * ‖y‖ := Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (norm_nonneg _) (norm_nonneg _)
    _ = g * (‖x‖ * ‖y‖) := by simp

lemma sym_matvec_norm_bound (w : upper_triangle_function g) (x : Fin g → ℂ) : ‖sym w *ᵥ x‖ ≤ g * (‖w‖ * ‖x‖) :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    calc ‖(sym w *ᵥ x) i‖ = ‖∑ j, sym w i j * x j‖ := rfl
      _ ≤ ∑ j, ‖sym w i j * x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin g, ‖w‖ * ‖x‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (sym_entry_norm_bound w i j) (norm_le_pi_norm x j) (norm_nonneg _)
          (norm_nonneg _)
      _ = g * (‖w‖ * ‖x‖) := by simp

lemma symmetric_matrix_dot_product_symmetry_gaussian_theta_transformations_3 {τ : triplet_structure g} (hτ : τ.IsSymm) (x z : Fin g → ℂ) :
    x ⬝ᵥ τ *ᵥ z = z ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

end matrix_quadratic_form_bounds.good_uniformization_hypotheses.symmetrization_bounds
