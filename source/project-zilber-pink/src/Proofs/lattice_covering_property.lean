import Proofs.minimal_variety_hull

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic

variable {n : ℕ} (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def finite_image_property : Prop :=
  ∀ (c : separating_tuple L J₀ Γ) s d, ∀ P ∈ affine_set L J₀, ∃ F : Set (Fin n → ℝ), F.Finite ∧
    ∀ J ∈ algebraic_hull_set L L P, c.filtered_ring_structure_witt_verschiebung_filtration s d J → ∃ γ ∈ Γ, multiplicative_action_instance γ J ∈ F

def bounded_maximal_covering : Prop :=
  ∀ δ, ∃ C : ℕ, ∀ V, bounded_degree_cut L J₀ Γ δ V → {Q | Maximal (fun S => schneider_transcendence_height L J₀ Γ S ∧ S ⊆ V) Q}.encard ≤ C ∧
    ∀ S, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | schneider_transcendence_height L J₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (Fin n → ℝ), F.encard ≤ C ∧ ∀ T, schneider_transcendence_height L J₀ Γ T → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, multiplicative_action_instance γ J ∈ F

def intersection_extension_property : Prop :=
  ∀ (m : ℕ) (L' : structure_alt_jac m), ∀ P ∈ special_mu_set L', ∀ V S, is_irreducible_component_irreducible_component_dimension_3 L J₀ Γ V → IsLeast {S | structured_set_def L J₀ Γ S ∧ V ⊆ S} S →
    ∃ W, ring_like_structure_on_relation L J₀ Γ W ∧ ¬ V ⊆ W ∧ ∀ T, structured_set_def L J₀ Γ T → (T ∩ algebraic_hull_set L L' P).Nonempty →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def combined_lattice_properties : Prop :=
  ∀ (n : ℕ) (L : structure_alt_jac n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ special_mu_set L → galois_scheme_definitions L J₀ Γ →
    finite_image_property L J₀ Γ ∧ bounded_maximal_covering L J₀ Γ ∧ intersection_extension_property L J₀ Γ

end almost_complex_lattice_automorphic
