import Proofs.almost_complex_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic

def def_maximal_existence : Prop :=
  ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ special_mu_set L → galois_scheme_definitions L J₀ Γ →
    structural_properties L J₀ Γ ∧ ∀ V, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → {Q | Maximal (fun S => schneider_transcendence_height L J₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, schneider_transcendence_height L J₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => schneider_transcendence_height L J₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

end almost_complex_lattice_automorphic
