module
public import Proofs.dual_height_implication

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.valuation_of_determinant_is_power
open Dual

def valuative_extension_property_kaehler_differential_valuation_integrality_2 : Prop := ∀ (s : ultrametric_data) (L : Subfield dual_algebraic_closure_Q) (π : dual_algebraic_closure_Q) (C : Finset dual_algebraic_closure_Q), fiber_data_structure s s.v L π →
  ∃ (L' : Subfield dual_algebraic_closure_Q) (π' : dual_algebraic_closure_Q), L ≤ L' ∧ (C : Set dual_algebraic_closure_Q) ⊆ L' ∧ fiber_data_structure s s.v L' π'

def valuation_representation_property : Prop := dual_kaehler_jacobian_transcendence → dual_wronskian_transfer_dual_space_heights_3 → ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] (K : Subfield F) (g : ℕ)
  (φ : F) (x f : Fin g → F), φ ∈ K → (∀ i, x i ∈ K) → (∀ i, f i ∈ K) → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q f →
    ∃ ψ ∈ K, eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q ψ f

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems.valuation_of_determinant_is_power
