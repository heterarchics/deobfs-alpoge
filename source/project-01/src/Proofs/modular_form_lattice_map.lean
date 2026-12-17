import Proofs.abelian_smooth_model

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def scaled_lattice_function_definition (κ : ℂ) (k : ℕ) (z : V (Fin h)) (l : (Fin h → ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * sqrt_eight_lambda_eta 1 (main_result_degree_four k l) (relation_data_fast_growing_bounds_algebraic W) z

structure complex_integral_linear_map (v : V (Fin h) →ₗ[ℝ] V (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, affine_transform W (v a) = M *ᵥ affine_transform W a
  integral : ∀ l, ∃ m, v (lattice_span l) = lattice_span m

structure modular_form_like_structure (R : Subring ℂ) (r t : ℕ) (B : V (Fin h) → V (Fin h) → ℝ) (F : V (Fin h) → ℂ) : Prop where
  c_prime_is_valid : ∃ (v : V (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = ex (v a ⬝ᵥ affine_transform W a) * f (affine_transform W a)) ∧ ∀ a b, v a ⬝ᵥ affine_transform W b = v b ⬝ᵥ affine_transform W a + B a b
  period : ∀ l x, ex (B (r ^ 2 • lattice_span l) x) * F (x + r ^ 2 • lattice_span l) = ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (main_result_degree_four (r ^ i) l) ∈ R

end matrix_quadratic_forms_2
