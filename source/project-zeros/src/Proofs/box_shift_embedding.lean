module

public import Proofs.action_distance_zmod_shift

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.canonical_submodule_pair

open entropy_decomposition_determinant.probabilistic_independence_bounds

abbrev Box {σ : Type} (q : σ → ℕ) : Type := ∀ α, ZMod (q α)

abbrev root_continuity_and_factorization (Pl h_pl_type σ : Type) : Type := (Pl × Fin 2) ⊕ h_pl_type ≃ σ

namespace root_continuity_and_factorization

variable {Pl h_pl_type σ : Type} (e : root_continuity_and_factorization Pl h_pl_type σ)

def up (π : Pl) : σ := e (Sum.inl (π, 0))

def lo (π : Pl) : σ := e (Sum.inl (π, 1))

def is_lo (α : σ) : Prop := ∃ π, e.lo π = α

def is_up (α : σ) : Prop := ∃ π, e.up π = α

variable {q : σ → ℕ}

def box_shift (v : ℤ) (X : Box q) : Box q := fun α =>
  match e.symm α with
  | Sum.inl (π, i) =>
      if i = 0 then X α + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q α)) else X α
  | Sum.inr _ => X α

theorem box_shift_up_component (v : ℤ) (X : Box q) (π : Pl) :
    e.box_shift v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) := by
  simp [box_shift, up]

theorem box_shift_lo_component_invariant (v : ℤ) (X : Box q) (π : Pl) : e.box_shift v X (e.lo π) = X (e.lo π) := by
  simp [box_shift, lo]

theorem box_shift_residual_invariant (v : ℤ) (X : Box q) (j : h_pl_type) : e.box_shift v X (e (Sum.inr j)) = X (e (Sum.inr j)) := by
  simp [box_shift]

theorem translate_neg_left_inv (v : ℤ) (X : Box q) : e.box_shift (-v) (e.box_shift v X) = X := by
  funext α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · show e.box_shift (-v) (e.box_shift v X) (e.up π) = X (e.up π)
      rw [box_shift_up_component, box_shift_up_component, box_shift_lo_component_invariant]
      push_cast
      ring
    · show e.box_shift (-v) (e.box_shift v X) (e.lo π) = X (e.lo π)
      rw [box_shift_lo_component_invariant, box_shift_lo_component_invariant]
  · rw [box_shift_residual_invariant, box_shift_residual_invariant]

theorem translate_neg_right_inv (v : ℤ) (X : Box q) : e.box_shift v (e.box_shift (-v) X) = X := by
  have h := e.translate_neg_left_inv (-v) X
  rwa [neg_neg] at h

def rel_update (v : ℤ) : Box q ≃ Box q where
  toFun := e.box_shift v
  invFun := e.box_shift (-v)
  left_inv := e.translate_neg_left_inv v
  right_inv := e.translate_neg_right_inv v

theorem box_translation_fixes_unconstrained (v : ℤ) (X : Box q) (α : σ) (hα : ¬ e.is_up α) : e.rel_update v X α = X α := by
  show e.box_shift v X α = X α
  obtain ⟨x, rfl⟩ := e.surjective α
  rcases x with ⟨π, i⟩ | j
  · fin_cases i
    · exact absurd ⟨π, rfl⟩ hα
    · exact e.box_shift_lo_component_invariant v X π
  · exact e.box_shift_residual_invariant v X j

theorem box_translation_upper_bound_shift (v : ℤ) (X : Box q) (π : Pl) :
    e.rel_update v X (e.up π) = X (e.up π) + (((v * ((X (e.lo π)).val : ℤ) : ℤ)) : ZMod (q (e.up π))) :=
  e.box_shift_up_component v X π

theorem box_translation_preserves_uniform_fiber_cardinality [Fintype σ] [DecidableEq σ] [∀ α, NeZero (q α)] (v : ℤ) :
    uniform_fiber_cardinality (e.rel_update (q := q) v) :=
  equiv_is_valid _

end root_continuity_and_factorization

end spectral_character_approximation.canonical_submodule_pair
