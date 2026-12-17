import Proofs.dual_basis_norm_bound

noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open MvPolynomial

private lemma norm_zero_poly {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    bounded_degree_coeff_condition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

private lemma norm_variable_exp {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    bounded_degree_coeff_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le

private lemma mv_poly_bound_add {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : bounded_degree_coeff_condition ℓ k P B) (hQ : bounded_degree_coeff_condition ℓ k Q B') : bounded_degree_coeff_condition ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)

private lemma norm_const_mul_le {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : bounded_degree_coeff_condition ℓ k P B) : bounded_degree_coeff_condition ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma norm_mono_x {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : bounded_degree_coeff_condition ℓ k P B) : bounded_degree_coeff_condition ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem norm_bound_closure_properties_main_a : norm_bound_closure_properties := fun _ _ _ ℓ _ _ =>
  ⟨norm_zero_poly ℓ _, norm_variable_exp ℓ, fun _ _ hP hQ => mv_poly_bound_add hP hQ,
    fun _ n hP => norm_const_mul_le n hP, fun _ hk hB hP => norm_mono_x hk hB hP⟩

theorem norm_bound_closure_properties_main_b : norm_bound_closure_properties := norm_bound_closure_properties_main_a

end bounded_height_framework_2.algebraic_number_theory_minkowski
