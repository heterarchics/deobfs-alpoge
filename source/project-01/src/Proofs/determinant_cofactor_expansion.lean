import Proofs.dual_basis_determinant

noncomputable section

open Matrix

namespace bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.determinant_cofactor_expansion

open bounded_height_framework_2.main_multivariable_approximation bounded_height_framework_2.main_multivariable_approximation.dual_basis_determinant

theorem determinant_expansion_along_column {c P : ℕ} (G : Fin (c + 1) → complex_vector_main_multivariable_approximation P) (β : Fin (c + 1) → Fin P) (l : Fin P)
    (w : complex_vector_main_multivariable_approximation P) :
    (bordered_matrix_def G (Fin.cons l β) w).det = w l * (Matrix.of fun a b => G a (β b)).det +
      ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (bordered_matrix_def (fun a' => G (a.succAbove a')) β w).det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : (bordered_matrix_def G (Fin.cons l β) w).submatrix (Fin.succAbove 0) Fin.succ =
      Matrix.of fun a b => G a (β b) := by
    ext x y
    simp [bordered_matrix_def, Fin.succAbove_zero]
  have hs : ∀ a : Fin (c + 1), (bordered_matrix_def G (Fin.cons l β) w).submatrix a.succ.succAbove Fin.succ =
      bordered_matrix_def (fun a' => G (a.succAbove a')) β w := by
    intro a
    ext x y
    refine Fin.cases ?_ (fun x => ?_) x
    · simp [bordered_matrix_def]
    · simp [bordered_matrix_def, Fin.succ_succAbove_succ]
  simp only [h0, hs]
  simp [bordered_matrix_def, Fin.val_succ]

theorem minor_scalar_vector_decomposition {c P : ℕ} (G : Fin (c + 1) → complex_vector_main_multivariable_approximation P) (β : Fin (c + 1) → Fin P)
    (s : Fin (c + 1) → complex_vector_main_multivariable_approximation P) (w : complex_vector_main_multivariable_approximation P) (hG : ∀ a, G a ∈ Submodule.span ℂ (Set.range s))
    (hw : w ∈ Submodule.span ℂ (Set.range s)) :
    (Matrix.of fun a b => G a (β b)).det • w =
      ∑ a : Fin (c + 1), ((-1) ^ (a : ℕ) * (bordered_matrix_def (fun a' => G (a.succAbove a')) β w).det) • G a := by
  ext l
  have hz : (bordered_matrix_def G (Fin.cons l β) w).det = 0 := by
    have hB : bordered_matrix_def G (Fin.cons l β) w =
        Matrix.of fun a b => (vecCons w G a) ((Fin.cons l β : Fin (c + 2) → Fin P) b) := by
      refine Matrix.ext fun a b => ?_
      refine Fin.cases ?_ (fun a => ?_) a <;> simp [bordered_matrix_def]
    rw [hB]
    refine det_zero_when_spanned _ s (fun a => ?_) _
    refine Fin.cases ?_ (fun a => ?_) a
    · simpa using hw
    · simpa using hG a
  rw [determinant_expansion_along_column] at hz
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  have : ∑ a : Fin (c + 1), (-1) ^ ((a : ℕ) + 1) * G a l * (bordered_matrix_def (fun a' => G (a.succAbove a')) β w).det =
      -∑ a : Fin (c + 1), (-1) ^ (a : ℕ) * (bordered_matrix_def (fun a' => G (a.succAbove a')) β w).det * G a l := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [this] at hz
  linear_combination hz

end bounded_height_framework_2.main_multivariable_approximation.cone_bound_implication_chain.determinant_cofactor_expansion
