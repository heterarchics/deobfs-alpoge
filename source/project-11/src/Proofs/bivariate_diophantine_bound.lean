import Proofs.diophantine_auxiliary_bounds
import Proofs.log_abs_poly_height_bounds

section

noncomputable section
namespace multivariate_polynomial_homogeneous.liouville_witt_cardinality
open bounded_height_framework bounded_height_framework.diophantine_approximation_bounds_2 MvPolynomial

theorem homogeneous_bivariate_diophantine_bound {d k Q : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF :
    F.IsHomogeneous d)
    (hdk : d ≤ k) (hk : 1 ≤ k) (hL : 1 ≤ poly_coefficient_norm F) (hQ : (Q : ℝ) * Real.log (poly_coefficient_norm F) ≤ J) (j : Unit) :
    height_bound_algebraic_independence k Q J (phi_polynomial_shift F j) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [totalDegree_X]
      exact hk
    · exact (totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk)
  · have h1 := homogenization_diophantine_bounds.Liouville.log_bound_by_real_R hL
      (homogenization_diophantine_bounds.Liouville.coeff_abs_le_max_coeff_transformed F hL a j)
    have h2 : (Q : ℝ) * negation_vector ((phi_polynomial_shift F j).coeff a) ≤ Q * Real.log (poly_coefficient_norm F) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    linarith

theorem eval_at_is_zero (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : Unit) : eval (evaluation_triple F x y) (phi_polynomial_shift F j)
    = 0 := by
  simp only [phi_polynomial_shift, map_sub, eval_X, eval_rename]
  have coeff_complex_height_bound : (evaluation_triple F x y ∘ Fin.castSucc : Fin 2 → ℤ) = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [coeff_complex_height_bound]
  exact sub_self _

theorem solution_bound_for {k Q : ℕ} {J : ℝ} (hk : 1 ≤ k) (left_kernel_of_one_minus_eps : 0 ≤ J) (j : ℕ) (f : Fin 2) :
    height_bound_algebraic_independence k Q J (poly_shift_sequence j f) := by
  have key : ∀ P : MvPolynomial (Fin 3) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) → height_bound_algebraic_independence k Q J P
      :=
    fun P hP hc => ⟨hP.trans hk, fun a => by
      rw [homogenization_diophantine_bounds.Liouville.log_bound_for_small_integer (hc a), mul_zero]
      exact left_kernel_of_one_minus_eps⟩
  have hX : ∀ i : Fin 3, height_bound_algebraic_independence k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X']
      split_ifs <;> simp
  have h1 : height_bound_algebraic_independence k Q J (1 : MvPolynomial (Fin 3) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> fin_cases f
  · exact hX 1
  · exact h1
  · exact hX 0
  · exact hX 1

theorem eval_at_zero_liouville_witt_cardinality (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (f : Fin 2) :
    eval (evaluation_triple F x y) (poly_shift_sequence 0 f) = ![y, 1] f := by
  fin_cases f <;> simp [poly_shift_sequence, evaluation_triple]

theorem eval_at_succ (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (j : ℕ) (f : Fin 2) :
    eval (evaluation_triple F x y) (poly_shift_sequence (j + 1) f) = ![x, y] f := by
  fin_cases f <;> simp [poly_shift_sequence, evaluation_triple]

end multivariate_polynomial_homogeneous.liouville_witt_cardinality
