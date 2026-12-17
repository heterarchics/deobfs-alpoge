module

public import Proofs.rep_decomposition_irreducibles
public import Proofs.irreducible_rep_intertwiner
public import Proofs.schur_irreducible_lemma

@[expose] public section

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem existence_of_complete_irreducible_representation_list :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧
      ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (ρ : Representation ℂ G V), ρ.IsIrreducible → ∃ j, Nonempty (ρ.Equiv (σ j)) := by
  obtain ⟨k, E, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, σ, hσ, ⟨e⟩⟩ :=
    representation_decomposition_existence (G := G) (Representation.ofMulAction ℂ G G)
  refine ⟨k, E, i_two_ge_one, alpha_plus_three_le_two_pow_i_two, index_type_d_lower_bound_one, σ, hσ, ?_⟩
  intro V _ _ _ ρ hρ
  obtain ⟨f, hf⟩ := irreducible_rep_nonzero_intertwiner ρ hρ
  refine schur_lemma_irreducible_equiv ρ σ hρ hσ (e.toIntertwiningMap.comp f) ?_
  intro h
  apply hf
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  have h1 := congrArg
    (fun φ : Representation.IntertwiningMap ρ (pi_representation σ) => e.symm (φ v)) h
  simpa [Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.symm_apply_apply] using h1

end

end spectral_character_approximation.representation_invariants
