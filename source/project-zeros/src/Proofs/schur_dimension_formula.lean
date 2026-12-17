module

public import Proofs.rep_invariants_laplace
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace spectral_character_approximation.representation_invariants

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

def determinant_row_operations.equiv_intertwining_linear_equiv {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (φ : ρ.Equiv σ) :
    Representation.IntertwiningMap ρ σ ≃ₗ[ℂ] Representation.IntertwiningMap ρ ρ where
  toFun f := φ.symm.toIntertwiningMap.comp f
  invFun g := φ.toIntertwiningMap.comp g
  map_add' f g := Representation.IntertwiningMap.add_comp ..
  map_smul' a f := Representation.IntertwiningMap.comp_smul ..
  left_inv f := Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
    simp [Representation.IntertwiningMap.comp_apply]
  right_inv g := Representation.IntertwiningMap.ext <| LinearMap.ext fun v => by
    simp [Representation.IntertwiningMap.comp_apply]

open Classical in
theorem schur_dimension_formula {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : ρ.IsIrreducible) (hσ : σ.IsIrreducible) :
    Module.finrank ℂ (ρ.linHom σ).invariants = if Nonempty (ρ.Equiv σ) then 1 else 0 := by
  rw [(Representation.invariantsEquivIntertwiningMap ρ σ).finrank_eq]
  split_ifs with h
  · obtain ⟨φ⟩ := h
    rw [(determinant_row_operations.equiv_intertwining_linear_equiv φ).finrank_eq]
    exact Representation.IsIrreducible.finrank_intertwiningMap_self ρ
  · haveI : IsEmpty (ρ.Equiv σ) := not_nonempty_iff.mp h
    exact Module.finrank_zero_of_subsingleton

end

end spectral_character_approximation.representation_invariants
