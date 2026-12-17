module

public import Proofs.induced_character_orthogonality_2

@[expose] public section

namespace spectral_character_approximation

open scoped Classical

open Module


def is_linear_combination_of_induced_chars {G : Type*} [Group G] [Fintype G] (f : G → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (ψ : ∀ i, H i →* ℂˣ) (n : ι → ℤ),
    ∀ g : G, f g = ∑ i, (n i : ℂ) * induced_character (H i) (ψ i) g

def has_cyclic_normal_p_subgroup (H : Type*) [Group H] : Prop :=
  ∃ (p : ℕ) (C : Subgroup H), p.Prime ∧ IsCyclic C ∧ C.Normal ∧ (Nat.card C).Coprime p ∧
    ∃ k : ℕ, C.index = p ^ k

def is_irreducible_representation {H W : Type*} [Group H] [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ H W) : Prop :=
  Nontrivial W ∧ ∀ U : Submodule ℂ W, (∀ h : H, ∀ u ∈ U, τ h u ∈ U) → U = ⊥ ∨ U = ⊤

end spectral_character_approximation
