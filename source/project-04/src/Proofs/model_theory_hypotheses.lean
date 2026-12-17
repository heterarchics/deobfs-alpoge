import Proofs.transcendence_bound_scheme

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures
open MvPolynomial IntermediateField special_subvariety_dynamical_conjectures GT
open derivation_approximation_framework.span_relation_weighted_sum_generators (main_sieve_estimate morphism_group)

def surjective_pair_condition {k : Type} [Field k] {N : ℕ} (σ : ℕ) (X : Set (Fin N → k)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ξ : Fin N → L) (W : IntermediateField k L),
    (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) ∧ W ≤ adjoin k (Set.range ξ) ∧ W ≠ ⊥ ∧ orbit_quotient_type σ k W
def def_main_hypothesis_A : Prop := uniform_degree_bound_scheme fun σ B K X => surjective_pair_condition σ X → prime_ideal_approximation B K X
def def_main_hypothesis_B : Prop := uniform_degree_bound_scheme fun σ B K X => ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ B ∧ morphism_group K X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, is_prime_variety X Z ∧ main_sieve_estimate B Z ∧ ¬ surjective_pair_condition σ Z
def step_finite_decomposition : Prop := ∀ n : ℕ, ∃ σ, ∀ (k K : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field K] [Algebra k K], Algebra.trdeg k K ≤ n → transcendence_basis_derivation_property k K → orbit_quotient_type σ k K
def def_main_hypothesis_D : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ σ, ∀ n ∈ Set.Icc 1 σ, ∀ m ∈ Set.Icc 1 σ, ∀ (K R : Type) [Field K] [NumberField K] [Field R] [Algebra K R]
  (z : Fin n → R) (D : Fin n → Derivation K R R) (r : ℕ) (ψ : Fin r → R), Module.finrank ℚ K ≤ σ → derivation_approximation_framework.algebraic_elements_in_bottom K R →
  IsTranscendenceBasis K z → (Matrix.of fun i j => D i (z j)) = 1 →
  (∀ᶠ j : ℕ in Filter.atTop, Module.rank K (Submodule.span K {g | integrality_condition_valuation_transcendence D j g}) ≤ σ * j ^ n) →
  Submodule.span K (Set.range ψ) = {g | integrality_condition_valuation_transcendence D m g} → adjoin K {a | ∃ i j, a = ψ i / ψ j} = ⊤ →
    ∃ B ≤ G σ, ∃ P : MvPolynomial (Fin r) K, P.IsHomogeneous B ∧ aeval ψ P ≠ 0 ∧
      ∀ x, (∀ (e : ℕ) (Q : MvPolynomial (Fin r) K), Q.IsHomogeneous e → aeval ψ Q = 0 → eval x Q = 0) → eval x P = 0

def def_conjunction_of_hypotheses : Prop := def_main_hypothesis_A ∧ def_main_hypothesis_B ∧ step_finite_decomposition ∧ def_main_hypothesis_D
end transcendence_main_conjectures
