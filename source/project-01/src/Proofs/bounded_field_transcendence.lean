import Proofs.transcendence_bound_scheme

set_option autoImplicit false
namespace transcendence_main_conjectures
open MvPolynomial IntermediateField

def uniform_bound_property_transcendence_main_conjectures (p : ℕ → ℕ → ∀ (k L : Type) [Field k] [Field L] [Algebra k L], Prop) : Prop :=
  ∃ G : ℕ → ℕ, Computable G ∧ ∀ (k L : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] (σ N : ℕ) (X : Set (Fin N → k)) (ξ : Fin N → L),
    N ≤ σ → derivation_approximation_framework.field_data.main_sieve_estimate σ X → (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → adjoin k (Set.range ξ) = ⊤ → p σ (G σ) k L
def bounded_intermediate_subfields : Prop := uniform_bound_property_transcendence_main_conjectures fun σ B k L _ _ _ => {W : IntermediateField k L | bounded_by_iterate_transcendence_lift_instances σ k W}.encard ≤ B
def rational_point_structure : Prop := uniform_bound_property_transcendence_main_conjectures fun σ B k L _ _ _ => ∀ (W : Type) [Field W] [Algebra k W], bounded_by_iterate_transcendence_lift_instances σ k W → ENat.card (W →ₐ[k] L) ≤ B
end transcendence_main_conjectures
