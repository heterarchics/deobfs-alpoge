import Proofs.bounded_degree_varieties

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures GT
open derivation_approximation_framework.span_relation_weighted_sum_generators (main_sieve_estimate morphism_group)

def orbit_quotient_type (σ : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ m ≤ σ ∧ g ≠ 0 ∧ integrality_condition_valuation_transcendence D m g ∧ ∀ i, integrality_condition_valuation_transcendence D m (g * z i)
section
variable {k : Type} [Field k] {N : ℕ}
def valuation_dominance_condition_main_multivariable_approximation (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin σ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ σ) ∧ b.totalDegree ≤ σ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ orbit_quotient_type σ k W
def prime_ideal_approximation (B : ℕ) (K : Set k) (X : Set (Fin N → k)) : Prop :=
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ morphism_group K X, eval x P = 0
end
def uniform_degree_bound_scheme (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (σ N : ℕ), N ≤ σ → ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ σ → ∀ X : Set (Fin N → k), main_sieve_estimate σ X → p σ (G σ) (K : Set k) X

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := uniform_degree_bound_scheme fun σ B K X => valuation_dominance_condition_main_multivariable_approximation σ X → prime_ideal_approximation B K X
def smooth_lift_on_base : Prop := uniform_degree_bound_scheme fun {k _ N} _ B K X => ∀ (F : MvPolynomial (Fin N) k) (δ : ℕ), 3 ≤ N → N < δ → F.IsHomogeneous δ →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → X = {x | eval x F = 0} → prime_ideal_approximation B K X
def implicit_function_data_main_multivariable_approximation : Prop := ∀ μ : ℕ → ℕ, Computable μ → uniform_degree_bound_scheme fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ ∃ e ≤ B, main_sieve_estimate e Z ∧ ¬ valuation_dominance_condition_main_multivariable_approximation (μ e) Z
def noetherian_fiberwise_analysis : Prop := uniform_degree_bound_scheme fun {k _ N} σ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → orbit_quotient_type σ k (adjoin k (Set.range ξ))) → (morphism_group K X).encard ≤ B

def field_galois_approximation : Prop := separating_polynomial_property_bounded_degree_variety_conjectures ∧ smooth_lift_on_base ∧ implicit_function_data_main_multivariable_approximation ∧ noetherian_fiberwise_analysis
end transcendence_main_conjectures
