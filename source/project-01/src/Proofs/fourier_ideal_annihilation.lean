import Proofs.divisibility_vanishing
import Proofs.main_conjecture_vanishing
import Proofs.empty_module

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

private theorem residue_formula {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_complex_matrix τ) (z : Fin g → ℂ)
    (f : Option (Fin g) → derivation_rank_kernel_structure g M) :
    det_option_matrix M f (τ, z) = extended_jacobian_determinant M τ z f / (2 * Real.pi * Complex.I) ^ g := by
  have e := det_mul_row (fun t : Option (Fin g) => t.elim (1 : ℂ) fun _ => (2 * Real.pi * Complex.I)⁻¹)
    (of fun s t : Option (Fin g) => t.elim (theta_series_with_shift_gaussian_theta_transformations_3 M τ z (f s)) fun j =>
      fderiv ℂ (fun w => theta_series_with_shift_gaussian_theta_transformations_3 M τ w (f s)) z (Pi.single j 1))
  rw [Fintype.prod_option] at e
  simp only [Option.elim_none, Option.elim_some, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
  rw [div_eq_inv_mul, ← inv_pow, extended_jacobian_determinant, ← e, det_option_matrix]
  congr 1
  ext s t
  cases t with
  | none => simp [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms]
  | some j =>
    have d := ((differentiability_of_complex_matrix_function h (f s)) z).hasFDerivAt.hasLineDerivAt (Pi.single j 1)
    simp only [HasLineDerivAt, ← Pi.single_smul, smul_eq_mul, mul_one] at d
    simp only [of_apply, Option.elim_some, derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, Sum.elim_inr, d.deriv, div_eq_inv_mul]

theorem ideal_containment_for_large_multiples_result : ideal_containment_for_large_multiples_gaussian_theta_transformations_3 := by
  intro g
  refine ⟨conductivity_threshold g, ?_, fun M hM hd τ h L _ _ i y hy hζ => ((main_conjecture_statement_holds_matrix_quadratic_forms_2 g M hM hd).1 τ h L i y hy hζ).1.ge⟩
  unfold conductivity_threshold def_factorial_power_bound bounding_constant_definition
  positivity

theorem monic_polynomial_annihilation_eventually_divisible : eventually_divisible_by_threshold_gaussian_theta_transformations_3 := by
  intro g
  obtain ⟨N, hN, h⟩ := is_matrix_quadratic_forms g
  refine ⟨N, hN, fun M hM hd f => ?_⟩
  obtain ⟨q, hq, e⟩ := (h M hM hd).2.1 f
  refine ⟨q, hq, fun τ z s t hτ => ?_⟩
  rw [← residue_formula hτ]
  convert e ((τ, z), s, t) hτ using 4
  ext r
  cases r <;> rfl

end matrix_quadratic_forms_2
