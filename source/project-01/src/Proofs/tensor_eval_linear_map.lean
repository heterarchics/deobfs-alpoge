module
public import Proofs.nonvanishing_height_scheme

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data

open MvPolynomial Matrix

namespace tensor_evaluation_height_bounds

def slice_finsupp {s g : ℕ} (μ : Fin s × Fin g →₀ ℕ) (b : Fin s) : Fin g →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => μ (b, j)

def tensor_eval_linear_map {s g : ℕ} {κ : Type} (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ) (c : Fin s → κ) :
    MvPolynomial (Fin s × Fin g) ℂ →ₗ[ℂ] ℂ :=
  (basisMonomials (Fin s × Fin g) ℂ).constr ℂ fun μ => ∏ b, h (c b) (monomial (slice_finsupp μ b) 1)

def is_linear_map_property : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
  (c : derivation_rank_kernel_structure g M × derivation_rank_kernel_structure g M), symmetric_positive_definite_complex_matrix τ → IsLinearMap ℂ (shifted_eval_sum τ c)

def tensor_nonvanishing_property : Prop := ∀ (g s n : ℕ) (κ : Type) [Fintype κ] [DecidableEq κ]
  (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ),
  (∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 → P.totalDegree ≤ n → ∃ c, h c P ≠ 0) →
  ∀ Q : MvPolynomial (Fin s × Fin g) ℂ, Q ≠ 0 → Q.totalDegree ≤ n →
    ∃ c : Fin s → κ, tensor_eval_linear_map h c Q ≠ 0

def tensor_product_factorization_tensor_evaluation_height_bounds : Prop := ∀ (g s D : ℕ) (κ : Type) (h : κ → MvPolynomial (Fin g) ℂ →ₗ[ℂ] ℂ)
  (c : Fin s → κ) (k : Fin D → Fin s) (ℓ : Fin D → MvPolynomial (Fin g) ℂ),
  tensor_eval_linear_map h c (∏ t, rename (fun j => (k t, j)) (ℓ t)) = ∏ b, h (c b) (∏ t with k t = b, ℓ t)

def determinant_substitution_identity_tensor_evaluation_height_bounds_3 : Prop := ∀ (g s D : ℕ) (ε : Type) [Fintype ε] [DecidableEq ε] (h : ε → Fin g → ℂ)
  (Λ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → ε) (Ψ : MvPolynomial (Fin s × Fin g) ℂ), IsUnit Λ.det →
  Ψ.IsHomogeneous D →
  aeval (fun p : Fin s × ε => ∑ j, if E j = p.2 then
      rename (fun l => (p.1, l)) (((Matrix.of fun i => h (E i) ᵥ* Λ).map C).updateRow j X).det else 0)
      (aeval (fun q : Fin s × Fin g => ∑ e, C (h e q.2) * X (q.1, e)) Ψ) =
    C ((Matrix.of fun i => h (E i) ᵥ* Λ).det ^ D) *
      aeval (fun q : Fin s × Fin g => ∑ l, C (Λ⁻¹ l q.2) * X (q.1, l)) Ψ

end tensor_evaluation_height_bounds

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
