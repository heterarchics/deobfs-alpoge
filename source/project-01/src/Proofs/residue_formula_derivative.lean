import Proofs.divisibility_vanishing
import Proofs.gaussian_theta_transitivity
import Proofs.gaussian_summability_theta

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

private theorem partial_deriv_equals_fderiv_single {g : ℕ} {f : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hf : DifferentiableAt ℂ f z) (j : Fin g) :
    deriv (fun t : ℂ => f (z + Pi.single j t)) 0 = fderiv ℂ f z (Pi.single j 1) := by
  have has_deriv_at_smul_single : (fun t : ℂ => z + Pi.single j t) = fun t => z + t • (Pi.single j 1 : Fin g → ℂ) := by
    funext t
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  have hd : HasDerivAt (fun t : ℂ => z + Pi.single j t) (Pi.single j 1) 0 := by
    rw [has_deriv_at_smul_single]
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (Pi.single j (1 : ℂ) : Fin g → ℂ)).const_add z
  have hz : z + Pi.single j (0 : ℂ) = z := by simp
  have hf' : HasFDerivAt f (fderiv ℂ f z) (z + Pi.single j (0 : ℂ)) := by
    rw [hz]
    exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hd).deriv

private theorem residue_formula {g M : ℕ} (I : Option (Fin g) → derivation_rank_kernel_structure g M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (z : Fin g → ℂ) (hτ : symmetric_positive_definite_complex_matrix τ) :
    matrix_quadratic_forms_2.det_option_matrix M I (τ, z) =
      extended_jacobian_determinant M τ z I / (2 * Real.pi * Complex.I) ^ g := by
  set c : ℂ := 2 * Real.pi * Complex.I with hc
  have h_matrix_def : (of fun s t : Option (Fin g) =>
      matrix_quadratic_forms_2.derivative_coefficient_map M (τ, z) (.inr (I s)) (.inl (t.elim (.inl true) .inr))) =
      (of fun s t : Option (Fin g) => t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (I s)) fun j =>
        fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (I s)) z (Pi.single j 1)) *
        diagonal (fun t : Option (Fin g) => t.elim 1 fun _ => c⁻¹) := by
    ext s t
    rw [mul_diagonal]
    cases t with
    | none => simp [matrix_quadratic_forms_2.derivative_coefficient_map, matrix_quadratic_forms_2.evaluation_map_matrix_quadratic_forms]
    | some j =>
      have hdiff := riemann_theta_function_differentiable g M τ (I s) hτ z
      simp only [of_apply, Option.elim_some]
      rw [matrix_quadratic_forms_2.derivative_coefficient_map]
      simp only [matrix_quadratic_forms_2.evaluation_map_matrix_quadratic_forms, Sum.elim_inr]
      rw [partial_deriv_equals_fderiv_single hdiff j, div_eq_mul_inv]
  unfold matrix_quadratic_forms_2.det_option_matrix extended_jacobian_determinant
  rw [h_matrix_def, det_mul, det_diagonal, Fintype.prod_option]
  simp [Finset.prod_const, div_eq_mul_inv]

theorem eventually_divisible_by_threshold_gaussian_theta_transformations_2 : eventually_divisible_by_threshold_gaussian_theta_transformations_3 := by
  intro g
  obtain ⟨N, hN, h⟩ := matrix_quadratic_forms_2.is_matrix_quadratic_forms g
  refine ⟨N, hN, fun M hM hd I => ?_⟩
  obtain ⟨q, hq, hrel⟩ := (h M hM hd).2.1 I
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  have hx : (fun r : matrix_quadratic_forms_2.doubled_state_space g M =>
      ((if r.isRight then t else s : ℂˣ) : ℂ) * matrix_quadratic_forms_2.evaluation_map_matrix_quadratic_forms M (τ, z) r) =
      Sum.elim (fun c => (s : ℂ) * theta_series_zero_linear_term M τ c)
        (fun c => (t : ℂ) * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) := by
    funext r
    cases r <;> simp [matrix_quadratic_forms_2.evaluation_map_matrix_quadratic_forms]
  have key := hrel ((τ, z), s, t) hτ
  simp only at key
  rw [hx, residue_formula I z hτ] at key
  exact key

end bounded_height_framework_2.gaussian_theta_transformations
