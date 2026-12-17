module

public import Proofs.rep_invariants_laplace
public import Proofs.reducible_rep_decomposition

@[expose] public section

namespace spectral_character_approximation.representation_invariants.irreducible_decomposition

noncomputable section

variable {G : Type} [Group G]

structure irreducible_complex_representation_data (G : Type) [Group G] where
  E : Type
  [addCommGroup : AddCommGroup E]
  [module : Module ℂ E]
  [finiteDimensional : FiniteDimensional ℂ E]
  σ : Representation ℂ G E

attribute [instance] irreducible_complex_representation_data.addCommGroup irreducible_complex_representation_data.module irreducible_complex_representation_data.finiteDimensional

theorem trivial_rep_decomposition {V : Type} [AddCommGroup V] [Module ℂ V] [Subsingleton V]
    (ρ : Representation ℂ G V) (P : Fin 0 → irreducible_complex_representation_data G) :
    Nonempty (ρ.Equiv (pi_representation fun j => (P j).σ)) :=
  ⟨Representation.Equiv.mk (LinearEquiv.ofSubsingleton V (∀ j, (P j).E))
    fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _⟩

theorem single_component_decomposition {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) :
    Nonempty (ρ.Equiv (pi_representation fun _ : Fin 1 => (irreducible_complex_representation_data.mk V ρ).σ)) := by
  let e : V ≃ₗ[ℂ] (Fin 1 → V) :=
    { toFun := fun x _ => x
      invFun := fun f => f 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun j => by fin_cases j; rfl }
  exact ⟨Representation.Equiv.mk e fun _ => LinearMap.ext fun _ => funext fun _ => rfl⟩

theorem binary_decomposition_lift {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] (ρ : Representation ℂ G V)
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) {k₁ k₂ : ℕ}
    (P₁ : Fin k₁ → irreducible_complex_representation_data G) (P₂ : Fin k₂ → irreducible_complex_representation_data G) (e : ρ.Equiv (ρ₁.prod ρ₂))
    (e₁ : ρ₁.Equiv (pi_representation fun j => (P₁ j).σ)) (e₂ : ρ₂.Equiv (pi_representation fun j => (P₂ j).σ)) :
    Nonempty (ρ.Equiv (pi_representation fun j => (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).σ)) := by
  let L : V ≃ₗ[ℂ] ∀ j, (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).E :=
    e.toLinearEquiv ≪≫ₗ (e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv) ≪≫ₗ
      (LinearEquiv.sumPiEquivProdPi ℂ (Fin k₁) (Fin k₂) fun s => (Sum.elim P₁ P₂ s).E).symm ≪≫ₗ
      (LinearEquiv.piCongrLeft ℂ (fun s => (Sum.elim P₁ P₂ s).E) finSumFinEquiv.symm).symm
  refine ⟨Representation.Equiv.mk L fun g => LinearMap.ext fun x => funext fun j => ?_⟩
  have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g x
  have h₁ := Representation.IntertwiningMap.isIntertwining _ _ e₁.toIntertwiningMap g (e x).1
  have h₂ := Representation.IntertwiningMap.isIntertwining _ _ e₂.toIntertwiningMap g (e x).2
  change (LinearEquiv.sumPiEquivProdPi ℂ (Fin k₁) (Fin k₂) fun s => (Sum.elim P₁ P₂ s).E).symm
      (e₁ (e (ρ g x)).1, e₂ (e (ρ g x)).2) (finSumFinEquiv.symm j) =
    (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).σ g
      ((LinearEquiv.sumPiEquivProdPi ℂ (Fin k₁) (Fin k₂) fun s => (Sum.elim P₁ P₂ s).E).symm
        (e₁ (e x).1, e₂ (e x).2) (finSumFinEquiv.symm j))
  simp only [Representation.Equiv.coe_toIntertwiningMap] at h h₁ h₂
  have hp : (ρ₁.prod ρ₂) g (e x) = (ρ₁ g (e x).1, ρ₂ g (e x).2) := rfl
  rw [h, hp, h₁, h₂]
  generalize finSumFinEquiv.symm j = s
  rcases s with i | i <;> rfl

theorem finite_group_representation_decomposition [Fintype G] (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n →
      ∃ (k : ℕ) (P : Fin k → irreducible_complex_representation_data G), (∀ j, (P j).σ.IsIrreducible) ∧
        Nonempty (ρ.Equiv (pi_representation fun j => (P j).σ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  rcases subsingleton_or_nontrivial V with hV | hV
  · exact ⟨0, Fin.elim0, fun j => j.elim0, trivial_rep_decomposition ρ _⟩
  by_cases hirr : ρ.IsIrreducible
  · exact ⟨1, fun _ => irreducible_complex_representation_data.mk V ρ, fun _ => hirr, single_component_decomposition ρ⟩
  obtain ⟨V₁, V₂, _, _, _, _, _, _, ρ₁, ρ₂, hd₁, hd₂, ⟨e⟩⟩ := reducible_rep_decomposes ρ hirr
  obtain ⟨k₁, P₁, hi₁, ⟨e₁⟩⟩ := ih _ (hn ▸ hd₁) V₁ ρ₁ rfl
  obtain ⟨k₂, P₂, hi₂, ⟨e₂⟩⟩ := ih _ (hn ▸ hd₂) V₂ ρ₂ rfl
  refine ⟨k₁ + k₂, fun j => Sum.elim P₁ P₂ (finSumFinEquiv.symm j), fun j => ?_,
    binary_decomposition_lift ρ ρ₁ ρ₂ P₁ P₂ e e₁ e₂⟩
  show (Sum.elim P₁ P₂ (finSumFinEquiv.symm j)).σ.IsIrreducible
  generalize finSumFinEquiv.symm j = s
  rcases s with i | i
  exacts [hi₁ i, hi₂ i]

end

end spectral_character_approximation.representation_invariants.irreducible_decomposition

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem representation_decomposition_existence {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∃ (k : ℕ) (E : Fin k → Type) (_ : ∀ j, AddCommGroup (E j)) (_ : ∀ j, Module ℂ (E j))
      (_ : ∀ j, FiniteDimensional ℂ (E j)) (σ : ∀ j, Representation ℂ G (E j)),
      (∀ j, (σ j).IsIrreducible) ∧ Nonempty (ρ.Equiv (pi_representation σ)) := by
  obtain ⟨k, P, hirr, he⟩ := irreducible_decomposition.finite_group_representation_decomposition _ V ρ rfl
  exact ⟨k, fun j => (P j).E, fun j => inferInstance, fun j => inferInstance, fun j => inferInstance,
    fun j => (P j).σ, hirr, he⟩

end

end spectral_character_approximation.representation_invariants
