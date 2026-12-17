import Proofs.bounded_degree_varieties

set_option autoImplicit false
namespace transcendence_main_conjectures.valuation_axioms_and_properties
open MvPolynomial IntermediateField GT
def bounded_family_operations (B : ℕ) (k L : Type) [Field k] [Field L] [Algebra k L] : Prop := {W : IntermediateField k L | transcendence_basis_derivation_property k W}.encard ≤ B ∧
  ∀ (W : Type) [Field W] [Algebra k W], transcendence_basis_derivation_property k W → ENat.card (W →ₐ[k] L) ≤ B
def number_field_counting_bounds : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (N δ : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L), derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate δ X →
  (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → bounded_family_operations (2 ^ (δ + 2) ^ 2 ^ (2 * N + 24)) k L
def derivation_growth_bounded_extension : Prop := ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (n v : ℕ) (z : Fin n → L) (D : Fin n → Derivation k L L), transcendence_basis_derivation_property k L →
  IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ᶠ j : ℕ in Filter.atTop, Module.finrank k (Submodule.span k {g | integrality_condition_valuation_transcendence D j g}) ≤ v * j ^ n) →
    bounded_family_operations (2 ^ (v + 2) ^ 2 ^ (4 * n + 44)) k L
end transcendence_main_conjectures.valuation_axioms_and_properties
