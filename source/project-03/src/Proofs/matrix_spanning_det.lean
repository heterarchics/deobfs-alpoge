import Proofs.roth_theorem_height_bound

namespace bounded_height_framework.V.height_bound_roth_theorem.place_determinant_log_bounds
open Matrix

theorem matrix_spanning_det_nonzero {F σ : Type} [Field F] [Fintype σ] [DecidableEq σ] {s r : ℕ}
    (P : Matrix (Fin s) σ F) (G : Matrix (Fin r) σ F) (hP : LinearIndependent F fun a => P a)
    (h_deformation : ∀ z : σ → F, ∃ y y', z = y ᵥ* P + y' ᵥ* G) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (g : κ → Fin r) (e : σ ≃ Fin s ⊕ κ),
      ((Matrix.of (Sum.elim (fun a => P a) fun c => G (g c))).submatrix e id).det ≠ 0 := by
  classical
  set v : Fin s ⊕ Fin r → σ → F := Sum.elim (fun a => P a) fun c => G c with boolean_component_weight
  have hs : LinearIndepOn F v (Set.range Sum.inl) := by
    rw [linearIndepOn_range_iff Sum.inl_injective]
    exact hP
  obtain ⟨b, -, quadratic_form_bound_by_rank, lin_indep_ext, hb⟩ := exists_linearIndepOn_extension hs (Set.subset_univ _)
  let κ : Type := {c : Fin r // Sum.inr c ∈ b}
  let f : Fin s ⊕ κ → Fin s ⊕ Fin r := Sum.map id Subtype.val
  have hf : Function.Injective f :=
    Sum.map_injective.2 ⟨Function.injective_id, Subtype.val_injective⟩
  have hrange : Set.range f = b := by
    ext x
    constructor
    · rintro ⟨a | c, rfl⟩
      · exact quadratic_form_bound_by_rank ⟨a, rfl⟩
      · exact c.2
    · intro hx
      rcases x with a | c
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr ⟨c, hx⟩, rfl⟩
  set w : Fin s ⊕ κ → σ → F := Sum.elim (fun a => P a) fun c => G c.1 with hw
  have hwv : w = v ∘ f := by
    funext x
    rcases x with a | c <;> rfl
  have hli : LinearIndependent F w := by
    rw [hwv, ← linearIndepOn_range_iff hf, hrange]
    exact hb
  rw [← hrange, ← Set.range_comp, ← hwv] at lin_indep_ext
  have htop : ⊤ ≤ Submodule.span F (Set.range w) := by
    intro z _
    obtain ⟨y, y', rfl⟩ := h_deformation z
    rw [vecMul_eq_sum, vecMul_eq_sum]
    refine add_mem (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    · exact lin_indep_ext ⟨Sum.inl i, Set.mem_univ _, rfl⟩
    · exact lin_indep_ext ⟨Sum.inr i, Set.mem_univ _, rfl⟩
  have hcard : Fintype.card σ = Fintype.card (Fin s ⊕ κ) := by
    rw [← Module.finrank_fintype_fun_eq_card F, Module.finrank_eq_card_basis (Module.Basis.mk hli htop)]
  refine ⟨κ, inferInstance, inferInstance, Subtype.val, Fintype.equivOfCardEq hcard, ?_⟩
  have hunit : IsUnit ((Matrix.of w).submatrix (Fintype.equivOfCardEq hcard) id) := by
    rw [← linearIndependent_rows_iff_isUnit]
    exact hli.comp _ (Fintype.equivOfCardEq hcard).injective
  exact ((isUnit_iff_isUnit_det _).1 hunit).ne_zero

end bounded_height_framework.V.height_bound_roth_theorem.place_determinant_log_bounds
