module
public import Proofs.jacobian_hilbert_irreducibility

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.prime_ideal_derivations

open MvPolynomial Module Fintype

def prime_ideal_principal_factorization : Prop := ∀ (K κ σ : Type) [Field K] [CharZero K] [Fintype κ] [Fintype σ]
  (z : κ → K) (t : σ → κ) (q : Ideal (MvPolynomial κ ℚ)) (f : MvPolynomial σ ℚ),
  AlgebraicIndependent ℚ (z ∘ t) → (∀ k, IsIntegral (bounded_integral_presentation.adjoin_range_bounded_integral_presentation (z ∘ t)) (z k)) →
  IsIntegrallyClosed (bounded_integral_presentation.adjoin_range_bounded_integral_presentation z) → q.IsPrime → RingHom.ker (aeval (R := ℚ) z) ≤ q → Prime f →
  q.comap (rename t) = Ideal.span {f} →
    ∃ π ∈ q, ∀ a ∈ q, ∃ s ∉ q, ∃ b, s * a - b * π ∈ RingHom.ker (aeval (R := ℚ) z)

def submodule_rank_matrix_nonsingular : Prop := ∀ (L κ μ : Type) [Field L] [Fintype κ] [DecidableEq κ] (r : μ → κ → L) (n : ℕ)
  (V : Submodule L (κ → L)), n ≤ card κ → (∀ v : κ → L, (∀ i, ∑ j, r i j * v j = 0) → v ∈ V) →
  finrank L V ≤ n →
    ∃ (B : Finset κ) (e : B → μ), B.card + n = card κ ∧ (Matrix.of fun i j : B => r (e i) j).det ≠ 0

def prime_has_nonvanishing_derivative : Prop := ∀ (σ : Type) (f : MvPolynomial σ ℚ), Prime f → ∃ j, ¬ f ∣ pderiv j f

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.prime_ideal_derivations
