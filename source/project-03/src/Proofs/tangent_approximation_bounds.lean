module
public import Proofs.cone_lift_height

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.tangent_approximation_valuation_bounds

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding Matrix

def theta_spanning_condition : Prop := derivation_frobenius_formula → ∀ (𝒞 : Cone) (g r k : ℕ) (𝓗 : cone_polynomial_data 𝒞 g) (σ : Fin r ⊕ Fin k ≃ Fin g)
  (ι K τ : Type) [Field K] [CharZero K] [Fintype τ] [DecidableEq τ] (w : ι → K) (Λ : cone_lift_data 𝓗 σ w τ)
  (p : ℕ) [Fact p.Prime], ∃ ξ : 𝒞.θ → MvPolynomial ι ℤ, ∀ (S : Type) [CommRing S] (x : ι → S)
  (δ : MvPolynomial ι ℤ → S), (p : S) = 0 → val_in_adjoin w x → is_good_delta p (bounded_integral_presentation.kernel_eval_hom w) x δ → ∀ c,
    δ (X (Λ.point (.inl c))) =
      aeval x (ξ c) + ∑ t, δ (X (Λ.point (.inl (Λ.free t)))) * x (Λ.tangent t (.inl c)) ^ p

def equiv_extension_determinant_factorization : Prop := ∀ (S : Type) [Field S] (O : ValuationSubring S) (r k g : ℕ) (σ : Fin r ⊕ Fin k ≃ Fin g)
  (ν A : Fin r → Fin g → S) (h : Fin g → Fin g → S) (β : S), (∀ i e, O.valuation (A i ⬝ᵥ h e) ≤ O.valuation β) →
  ∃ E₂ : Fin k → Fin g, O.valuation ((Matrix.of h).det * (Matrix.of fun i i' => A i ⬝ᵥ ν i').det) ≤
    O.valuation (β ^ r * (Matrix.of fun i j => Sum.elim ν (h ∘ E₂) i (σ j)).det)

def p_adic_valuation_bound_tangent_approximation_valuation_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [Field S] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
  (O : ValuationSubring S) (t : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), O.valuation (algebraMap _ S t) ≤ 1

def valuation_subring_evaluation : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : cone_polynomial_data 𝒞 g) (b p : ℕ) [Fact p.Prime]
  (P : 𝓗.labeling_data (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)),
  (∀ l f e, (P.const l f e).IsWeightedHomogeneous 𝒞.action_2 (p * (𝒞.k₁ + 1) + b) ∧
    ∀ c, (P.lin l f e c).IsWeightedHomogeneous 𝒞.action_2 (p * 𝒞.k₁ + b)) →
  ∀ (S : Type) [Field S] [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (O : ValuationSubring S) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (ξ : 𝒞.θ → S) (a : 𝒞.θ), (∀ G ∈ 𝒞.I, aeval x G = 0) →
    (∀ l f e, ∑ c, aeval x (P.lin l f e c) * x (.inl c) ^ p = 0) → valuation_integrality_condition_admissible_structure_main_existence p O (x ∘ .inl) ξ a →
    ∀ l f e, O.valuation (P.branch_scalar x ξ l f e) ≤ O.valuation (x (.inl a) ^ (p * (𝒞.k₁ + 1) + b))

def padic_norm_integrality : Prop := ∀ (K ι : Type) [Field K] [Infinite K] (d : ℕ) (m : Fin d → MvPolynomial ι K)
  (z : Fin d → ι → K), (∀ j, eval (z j) (m j) ≠ 0) → ∃ c : Fin d → K, ∀ j, eval (z j) (∑ j', C (c j') * m j') ≠ 0

def linear_independent_column_existence : Prop := ∀ (K L : Type) [Field K] (r : ℕ) (v : Fin r → L → K), LinearIndependent K v →
  ∃ col : Fin r → L, (Matrix.of fun i i' => v i (col i')).det ≠ 0

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data.tangent_approximation_valuation_bounds
