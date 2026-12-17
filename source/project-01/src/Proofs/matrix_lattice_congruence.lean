import Proofs.theta_function_lattice_2
import Proofs.homogeneous_vanishing_scalar
import Proofs.empty_module

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix bounded_height_framework_2.gaussian_theta_transformations MvPolynomial

theorem matrix_eigenvalue_homogeneous_prop_holds : matrix_eigenvalue_homogeneous_prop := fun g => ⟨tower_exponent_bound_matrix_quadratic_forms g 2, by
  unfold tower_exponent_bound_matrix_quadratic_forms
  positivity, fun _ h _ _ => homogeneous_poly_vanishing_implies_scalar h two_ne_zero even_two⟩

theorem two_congruence_implies_lattice_membership_holds_matrix_quadratic_forms : two_congruence_implies_lattice_membership := by
  rintro g τ z z' h ⟨κ, -, e⟩
  obtain ⟨P, hP⟩ := symmetric_positive_definite_imaginary.lift_equiv_from_images h
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨a', rfl⟩ := P.surjective z'
  obtain ⟨d, -, hd⟩ := theta_function_proportional_to_lattice_sum (M := 2) h a
  obtain ⟨d', d₀, hd'⟩ := theta_function_proportional_to_lattice_sum (M := 2) h a'
  obtain ⟨l, hl⟩ := proportional_characteristics_differ_by_lattice h two_ne_zero even_two (a := a') (a' := a) (c := κ * d / d') (funext fun b => by
    have := congrFun e b
    simp only [theta_function_gaussian_theta_transformations_3, hP, hd, hd', Pi.smul_apply, smul_eq_mul] at this ⊢
    refine mul_left_cancel₀ (a := d' * bilinear_form_evaluation_matrix_quadratic_forms b) (mul_ne_zero d₀ (complex_exp_ne_zero_complex_exponential_fundamentals _)) (this.trans ?_)
    field_simp)
  refine ⟨l.1, l.2, ?_⟩
  rw [eq_add_of_sub_eq' hl, map_add, hP, omega_form_smul]
  rfl

end matrix_quadratic_forms_2
