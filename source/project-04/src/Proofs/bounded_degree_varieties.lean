import Proofs.field_extension_decomposition

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework.span_relation_weighted_sum_generators
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures GT

section
variable {k : Type} [Field k] {N : ℕ}
def main_sieve_estimate (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ T : Set (MvPolynomial (Fin N) k), (∀ A ∈ T, A.totalDegree ≤ δ) ∧ X = {x | ∀ A ∈ T, eval x A = 0}
def valuation_dominance_condition_main_multivariable_approximation (δ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (a : Fin δ → MvPolynomial (Fin N) k) (b : MvPolynomial (Fin N) k)
    (W : IntermediateField k L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ (∀ i, (a i).totalDegree ≤ δ) ∧ b.totalDegree ≤ δ ∧
    W = adjoin k (Set.range fun i => aeval ξ (a i) / aeval ξ b) ∧ W ≠ ⊥ ∧ transcendence_basis_derivation_property k W
def morphism_group (K : Set k) (X : Set (Fin N → k)) : Set (Fin N → k) := {x ∈ X | ∀ i, x i ∈ K}
end
def uniform_degree_bound_scheme (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ d : ℕ), ∃ B, ∀ t : Set k, AlgebraicIndepOn ℚ id t →
    ∀ K : IntermediateField (adjoin ℚ t) k, Module.rank (adjoin ℚ t) K ≤ d → ∀ X : Set (Fin N → k), main_sieve_estimate δ X → p δ B (K : Set k) X

def separating_polynomial_property_bounded_degree_variety_conjectures : Prop := uniform_degree_bound_scheme fun δ B K X => valuation_dominance_condition_main_multivariable_approximation δ X →
  ∃ P, P.totalDegree ≤ B ∧ (∃ x ∈ X, eval x P ≠ 0) ∧ ∀ x ∈ morphism_group K X, eval x P = 0
def implicit_function_data_main_multivariable_approximation : Prop := ∀ μ : ℕ → ℕ, uniform_degree_bound_scheme fun _ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧
  ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ ∃ e ≤ B, main_sieve_estimate e Z ∧ ¬ valuation_dominance_condition_main_multivariable_approximation (μ e) Z
def noetherian_fiberwise_analysis : Prop := uniform_degree_bound_scheme fun {k _ N} _ B K X => (∀ (L : Type) [Field L] [Algebra k L] (ξ : Fin N → L),
  (∀ P, (∀ x ∈ X, eval x P = 0) → aeval ξ P = 0) → transcendence_basis_derivation_property k (adjoin k (Set.range ξ))) → (morphism_group K X).encard ≤ B
def transfer_property_property : Prop := ∀ (ι ν : Type) [Fintype ι] [Fintype ν] (T : Set (MvPolynomial (ι ⊕ ν) ℚ)) (𝔭 : Ideal (MvPolynomial ι ℚ)), 𝔭.IsPrime →
  ∃ s ∉ 𝔭, ∃ g : Prop, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (c : ι → k), (∀ P ∈ 𝔭, aeval c P = 0) → aeval c s ≠ 0 →
    ∀ (L : Type) [Field L] [Algebra k L] (ξ : ν → L), (∀ P : MvPolynomial ν k, aeval ξ P = 0 ↔ ∀ x, (∀ A ∈ T, aeval (Sum.elim c x) A = 0) → eval x P = 0) →
      (transcendence_basis_derivation_property k (adjoin k (Set.range ξ)) ↔ g)

def field_galois_approximation : Prop := separating_polynomial_property_bounded_degree_variety_conjectures ∧ implicit_function_data_main_multivariable_approximation ∧ noetherian_fiberwise_analysis

end derivation_approximation_framework.span_relation_weighted_sum_generators
