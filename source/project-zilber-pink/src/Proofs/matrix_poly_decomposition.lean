import Proofs.automorphic_transfer_framework

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix Complex almost_complex_lattice_automorphic augmented_filter_structure
def e2_matrix_product {a b : Type} (s : MvPolynomial (a × b) ℂ) (F : Matrix a b ℂ) : ℂ := MvPolynomial.eval (fun p => F p.1 p.2) s
def nullstellensatz_closure : Prop := universal_tuple_predicate fun n D μ₀ g r B _ e => ∃ (q : ℕ) (s : MvPolynomial (Fin n × Fin (good_dim D μ₀)) ℂ), 0 < q ∧
  (∀ (F : Matrix _ _ ℂ) (u : sq_matrix (good_dim D μ₀) ℂ), e2_matrix_product s (F * u) = u.det ^ q * e2_matrix_product s F) ∧ ∀ μ F, matrix_factorization_of_submodule D μ₀ μ F → e2_matrix_product s (of F) ≠ 0 ∧
    ∀ (γ : gl_int n) (β : matrix_quadratic_form_bounds.multiplicative_submultiplicative (g + r)) (δ : gl_int B.D.n), theta_series_lie_algebra.fixes_low_vectors β → almost_complex_lattice_automorphic.preserves_structure B.D.L B.D.y₀ δ →
      e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * matrix_quadratic_form_bounds.omega_is_good β.1 = matrix_quadratic_form_bounds.omega_is_good β.1 * e.ρ x) →
      ∀ μ' ∈ affine_set D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = map_submodule_by_linear β δ (e.σ μ') ∧
        e2_matrix_product s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (matrix_quadratic_form_bounds.den β.1 (e.σ μ').1).det *
          B.D.twisted_determinant (δ.1.map (Int.cast : ℤ → ℂ)) (e.σ μ').2 ^ q = e2_matrix_product s (of F)
def matrix_factorization_prop : Prop := universal_tuple_predicate fun n D μ₀ g r B _ e => ∀ μ₁ ∈ affine_set D μ₀,
  (∀ F F', matrix_factorization_of_submodule D μ₀ μ₁ F → matrix_factorization_of_submodule D μ₀ μ₁ F' → ∃ u : sq_matrix (good_dim D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u) ∧
  ∃ L : Matrix (Fin n) (Fin (good_dim D μ₀)) (MvPolynomial (theta_series_lie_algebra.grid_pair (g + r) ⊕ Fin B.D.n) ℂ),
    matrix_factorization_of_submodule D μ₀ μ₁ (L.map (MvPolynomial.eval (to_lex_ordering (e.σ μ₁))) :) ∧ ∀ μ ∈ affine_set D μ₀,
      (ad D.L ℂ μ)ᵀ * L.map (MvPolynomial.eval (to_lex_ordering (e.σ μ))) = -L.map (MvPolynomial.eval (to_lex_ordering (e.σ μ)))
def decomposition_bound_prop : Prop := universal_tuple_predicate fun n D μ₀ g r B _ e => ∃ (l : matrix_quadratic_form_bounds.matrix_over (g + r) ℂ × vec_2 B.D.n ℂ →ₗ[ℂ] vec_2 n ℂ) (C : ℝ), ∀ μ ∈ affine_set D μ₀,
  μ = l (theta_series_lie_algebra.to_onnf_abbrev (e.σ μ).1, unit_conjugate (e.σ μ).2) ∧ ∃ a t, preserves_structure D μ₀ a ∧ t ∈ to_onnf_abbrev D.L D.w ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • unit_conjugate t ∧
    ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(theta_series_lie_algebra.at_5 (e.σ μ).1 i j).im|) ∧ ∀ F, matrix_factorization_of_submodule D μ₀ μ₀ F → matrix_factorization_of_submodule D μ₀ (a.map ofReal *ᵥ μ₀)
      ((a⁻¹.map ofReal)ᵀ * of F :) ∧ matrix_factorization_of_submodule D μ₀ μ ((1 + ad D.L ℂ (-(I • unit_conjugate t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :)
end automorphic_transfer_framework
