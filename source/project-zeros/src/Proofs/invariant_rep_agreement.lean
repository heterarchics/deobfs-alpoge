module

public import Proofs.rep_invariants_laplace
public import Proofs.reducible_rep_decomposition

@[expose] public section

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem trivial_rep_invariant_zero {N : invariant_function_on_reps G} (hN : is_additive_invariant N)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Subsingleton V]
    (ρ : Representation ℂ G V) : N V ρ = 0 := by
  have e : ρ.Equiv (ρ.prod ρ) :=
    Representation.Equiv.mk (LinearEquiv.ofSubsingleton V (V × V))
      (fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _)
  have h1 := hN.1 V (V × V) ρ (ρ.prod ρ) ⟨e⟩
  have h2 := hN.2 V V ρ ρ
  omega

theorem invariant_agrees_on_irreps_implies_all {N₁ N₂ : invariant_function_on_reps G} (h₁ : is_additive_invariant N₁) (h₂ : is_additive_invariant N₂)
    (hirr : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), ρ.IsIrreducible → N₁ V ρ = N₂ V ρ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : N₁ V ρ = N₂ V ρ := by
  suffices H : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n → N₁ V ρ = N₂ V ρ from
    H _ V ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [trivial_rep_invariant_zero h₁ ρ, trivial_rep_invariant_zero h₂ ρ]
  · by_cases hρ : ρ.IsIrreducible
    · exact hirr V ρ hρ
    · obtain ⟨V₁, V₂, i₁, m₁, f₁, i₂, m₂, f₂, ρ₁, ρ₂, hr₁, hr₂, ⟨e⟩⟩ := reducible_rep_decomposes ρ hρ
      have a := ih (Module.finrank ℂ V₁) (by omega) V₁ ρ₁ rfl
      have b := ih (Module.finrank ℂ V₂) (by omega) V₂ ρ₂ rfl
      rw [h₁.1 V (V₁ × V₂) ρ (ρ₁.prod ρ₂) ⟨e⟩, h₂.1 V (V₁ × V₂) ρ (ρ₁.prod ρ₂) ⟨e⟩,
        h₁.2 V₁ V₂ ρ₁ ρ₂, h₂.2 V₁ V₂ ρ₁ ρ₂, a, b]

end

end spectral_character_approximation.representation_invariants
