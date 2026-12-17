module

public import Proofs.theta_series_analyticity_4

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g : ℕ}

private theorem constant_matrix_modular_form (a : ℂ) :
    complex_differentiability_on_positive_definite (fun _ : Matrix (Fin g) (Fin g) ℂ => a) :=
  fun _ _ _ => differentiableAt_const a

private theorem modular_form_addition {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : complex_differentiability_on_positive_definite F) (hG : complex_differentiability_on_positive_definite G) :
    complex_differentiability_on_positive_definite (fun τ => F τ + G τ) :=
  fun τ hτ D => (hF τ hτ D).add (hG τ hτ D)

private theorem modular_form_multiplication {F G : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : complex_differentiability_on_positive_definite F) (hG : complex_differentiability_on_positive_definite G) :
    complex_differentiability_on_positive_definite (fun τ => F τ * G τ) :=
  fun τ hτ D => (hF τ hτ D).mul (hG τ hτ D)

public theorem modular_form_ring_instance : polynomial_combination_analyticity := by
  intro g σ F hF P
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C]
    exact ⟨constant_matrix_modular_form _, continuousOn_const⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨modular_form_addition hp.1 hq.1, hp.2.add hq.2⟩
  | mul_X p s hp =>
    simp only [map_mul, aeval_X]
    exact ⟨modular_form_multiplication hp.1 (hF s).1, hp.2.mul (hF s).2⟩

end bounded_height_framework_2.gaussian_theta_transformations
