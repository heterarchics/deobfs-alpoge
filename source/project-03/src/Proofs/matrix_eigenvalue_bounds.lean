import Proofs.growth_bound_functions
import Proofs.theta_series_quadratic_forms_3
import Proofs.theta_series_deformation
import Proofs.periodic_invariant_nonvanishing

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix bounded_height_framework.gaussian_theta_transformations bounded_height_framework.gaussian_theta_transformations.height_discriminant_degree_bounds MvPolynomial

private theorem matrix_eigenvalue_expansion {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) (a : V (Fin g)) :
    theta_function_gaussian_theta_transformations_3 N Ω (affine_transform Ω a) = ex (-(embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)) • fun b => bilinear_form_evaluation_matrix_quadratic_forms b * lift_to_away_den N Ω a b := by
  funext b
  have e := congrFun (theta_inr_evaluation (P := (Ω, affine_transform Ω a)) h b) (.inl (.inl true))
  simp only [derivative_coefficient_map, evaluation_map_matrix_quadratic_forms, Sum.isRight_inr, ite_true, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, theta_series_term_matrix_quadratic_forms,
    basis_expansion_function, one_mul] at e
  rw [theta_function_gaussian_theta_transformations_3, e, Pi.smul_apply, smul_eq_mul, theta_shift_identity_matrix_quadratic_forms_2 h, symmetric_form_expansion h.1, ← mul_assoc, mul_mul_mul_comm,
    ← complex_exp_add_complex_exponential_fundamentals, neg_add_cancel, complex_exp_at_zero_equals_one, one_mul]

theorem unnamed_matrix_quadratic_forms_2 : uniform_vanishing_bound_height_discriminant_degree_bounds product_nk := by
  intro g N k hN h₂ hk
  refine ⟨Nat.mul_pos hN hk, fun τ G h hG hz z => ?_⟩
  have even := even_iff_two_dvd.2 h₂
  obtain ⟨P, hP⟩ := symmetric_positive_definite_imaginary.lift_equiv_from_images h
  obtain ⟨a, rfl⟩ := P.surjective z
  have link (a) : eval (theta_function_gaussian_theta_transformations_3 N τ (affine_transform τ a)) G = 0 ↔
      eval (fun b => bilinear_form_evaluation_matrix_quadratic_forms b * lift_to_away_den N τ a b) G = 0 := by
    rw [matrix_eigenvalue_expansion h, eval_homogeneous_scalar_mul_gaussian_theta_transformations hG, mul_eq_zero_iff_left (pow_ne_zero _ (complex_exp_ne_zero_complex_exponential_fundamentals _))]
  rw [hP, link]
  by_contra ne
  obtain ⟨l, hl⟩ := (periodic_eigenform_structure.eval (x := fun a b => bilinear_form_evaluation_matrix_quadratic_forms b * lift_to_away_den N τ a b) (w := 1)
    (fun b => (periodic_eigenform_structure.const _).mul (theta_weighted_homogeneous h even b)) hG).nonvanishing_at_lattice_point h even (Nat.mul_pos hN hk).ne'
    dvd_rfl (Function.ne_iff.2 ⟨a, ne⟩)
  refine hl ((link _).1 ?_)
  rw [scaled_lattice_vector_matrix_quadratic_forms_2, omega_form_smul, Complex.ofReal_inv, Complex.ofReal_natCast]
  exact hz l.1 l.2

end matrix_quadratic_forms
