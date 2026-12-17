module

public import Proofs.rep_invariants_laplace

@[expose] public section

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

namespace pi_rep_invariants

theorem pi_representation_apply {ι : Type} {E : ι → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)]
    (σ : ∀ i, Representation ℂ G (E i)) (g : G) (x : ∀ i, E i) (i : ι) :
    pi_representation σ g x i = σ i g (x i) := rfl

def invariants_pi_equiv {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} {E : ι → Type}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] (ρ : Representation ℂ G V)
    (σ : ∀ i, Representation ℂ G (E i)) :
    (ρ.linHom (pi_representation σ)).invariants ≃ₗ[ℂ] ∀ i, (ρ.linHom (σ i)).invariants where
  toFun f i := ⟨LinearMap.proj i ∘ₗ f.1, fun g => by
    ext v
    have h := congrArg (fun F : V →ₗ[ℂ] (∀ j, E j) => F v i) (f.2 g)
    simpa only [Representation.linHom_apply, LinearMap.comp_apply, pi_representation_apply,
      LinearMap.proj_apply] using h⟩
  invFun F := ⟨LinearMap.pi fun i => (F i).1, fun g => by
    ext v i
    have h := congrArg (fun F' : V →ₗ[ℂ] E i => F' v) ((F i).2 g)
    simpa only [Representation.linHom_apply, LinearMap.comp_apply, pi_representation_apply,
      LinearMap.pi_apply] using h⟩
  map_add' f f' := by
    funext i
    rfl
  map_smul' c f := by
    funext i
    rfl
  left_inv f := by
    ext v i
    rfl
  right_inv F := by
    funext i
    rfl

end pi_rep_invariants

theorem invariants_finrank_sum {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, AddCommGroup (E i)]
    [∀ i, Module ℂ (E i)] [∀ i, FiniteDimensional ℂ (E i)] (ρ : Representation ℂ G V)
    (σ : ∀ i, Representation ℂ G (E i)) :
    Module.finrank ℂ (ρ.linHom (pi_representation σ)).invariants =
      ∑ i, Module.finrank ℂ (ρ.linHom (σ i)).invariants := by
  rw [(pi_rep_invariants.invariants_pi_equiv ρ σ).finrank_eq, Module.finrank_pi_fintype]

end

end spectral_character_approximation.representation_invariants
