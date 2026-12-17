import Proofs.field_extension_decomposition

set_option autoImplicit false
namespace transcendence_main_conjectures
open IntermediateField GT

def equivariance_preserving : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ n : ℕ, ∀ m ≥ G n, ∀ (k N : Type) [Field k] [CharZero k] [Field N] [Algebra k N] (K : IntermediateField k N) [IsGalois K N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), derivation_approximation_framework.algebraic_elements_in_bottom k N → transcendence_basis_derivation_property k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → (∀ i, z i ∈ K) →
    adjoin k {a | ∃ g ∈ K, ∃ g' ∈ K, integrality_condition_valuation_transcendence D m g ∧ integrality_condition_valuation_transcendence D m g' ∧ a = g / g'} = K
def automorphism_count_bound_property : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (n : ℕ) (v : ℝ) (k N : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field N] [Algebra k N]
  (z : Fin n → N) (D : Fin n → Derivation k N N), transcendence_basis_derivation_property k N → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
    (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | integrality_condition_valuation_transcendence D j g}) : ℝ) ≤ v * j ^ n) → Finite (N ≃ₐ[k] N) ∧ (Nat.card (N ≃ₐ[k] N) : ℝ) ≤ G n * v
end transcendence_main_conjectures
