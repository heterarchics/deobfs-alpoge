import Proofs.fast_growing_bounds_algebraic_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic
open almost_complex_lattice_automorphic

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def bounded_finite_family_with_covering (C : ℕ) (𝒲 : Set (Set (Fin n → ℝ))) : Prop :=
  𝒲.Finite ∧ 𝒲.ncard ≤ C ∧ ∀ W ∈ 𝒲, ∃ Z, involutive_structure L J₀ Γ C Z ∧ supported_on_finset L J₀ Γ W Z

def uniform_bounding_function_property (C : ℕ → ℕ) : Prop := ∀ δ V, involutive_structure L J₀ Γ δ V →
  bounded_finite_family_with_covering L J₀ Γ (C δ) {Q | Maximal (fun S => schneider_transcendence_height L J₀ Γ S ∧ S ⊆ V) Q} ∧
  ∀ S, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → IsLeast {S | schneider_transcendence_height L J₀ Γ S ∧ V ⊆ S} S →
    (∃ 𝒲, bounded_finite_family_with_covering L J₀ Γ (C δ) 𝒲 ∧ (∀ W ∈ 𝒲, W ⊂ V) ∧ ∀ T, schneider_transcendence_height L J₀ Γ T →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ ⋃₀ 𝒲) ∧
    (dim L J₀ Γ V = 1 → ∃ F : Finset (Fin n → ℝ), F.card ≤ C δ ∧ ∀ T, schneider_transcendence_height L J₀ Γ T →
      dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S → ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, multiplicative_action_instance γ J ∈ F)

def graph_size_condition : Prop := ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ special_mu_set L → choice_admissibility L s → witt_eval2_map_commute L J₀ Γ s → uniform_bounding_function_property L J₀ Γ fun δ => ack 22 (δ + s + 1)

end fast_growing_bounds_algebraic
