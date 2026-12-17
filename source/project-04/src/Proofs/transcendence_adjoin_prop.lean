import Proofs.field_extension_decomposition

set_option autoImplicit false
namespace transcendence_main_conjectures
open IntermediateField GT

def growth_bound_monotonicity : Prop := ∀ n : ℕ, ∀ m ≥ ack 9 (n + 1), ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
  derivation_approximation_framework.algebraic_elements_in_bottom k K → transcendence_basis_derivation_property k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → adjoin k {a | ∃ g g', integrality_condition_valuation_transcendence D m g ∧ integrality_condition_valuation_transcendence D m g' ∧ a = g / g'} = ⊤
end transcendence_main_conjectures
