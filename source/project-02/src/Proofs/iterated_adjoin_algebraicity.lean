import Proofs.valuation_size_bounds

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem algIndep_outside_adjoin {σ β : Type} {x : σ → E} (hx : AlgebraicIndependent F x) (s : Set σ) (h : β → σ)
    (hi : Function.Injective h) (hs : ∀ b, h b ∉ s) : AlgebraicIndependent (adjoin F (x '' s)) (x ∘ h) :=
  algebraicIndependent_adjoin_iff.2 ((hx.adjoin_of_disjoint (t := sᶜ) disjoint_compl_right).comp
    (fun b => ⟨h b, hs b⟩) fun _ _ e => hi (congrArg Subtype.val e))

theorem adjoin_adjoin_eq_adjoin_union (S T : Set E) (z : E) : z ∈ adjoin (adjoin F S) T ↔ z ∈ adjoin F (S ∪ T) := by
  rw [← adjoin_adjoin_left]; rfl

theorem adjoin_adjoin_finrank_eq (S T : Set E) : finrank (adjoin (adjoin F S) T) E = finrank (adjoin F (S ∪ T)) E := by
  rw [← adjoin_adjoin_left]; rfl

theorem finite_dim_adjoin_iterated_iff_union (S T : Set E) :
    FiniteDimensional (adjoin (adjoin F S) T) E ↔ FiniteDimensional (adjoin F (S ∪ T)) E := by
  rw [← adjoin_adjoin_left]; rfl

theorem is_algebraic_adjoin_iterated_iff_union (S T : Set E) (z : E) :
    IsAlgebraic (adjoin (adjoin F S) T) z ↔ IsAlgebraic (adjoin F (S ∪ T)) z := by
  rw [← adjoin_adjoin_left]; rfl

theorem is_algebraic_of_range_subset {F' : Type} [Field F'] [Algebra F' E] (h : range (algebraMap F E) ⊆ range (algebraMap F' E))
    {z : E} (hz : IsAlgebraic F z) : IsAlgebraic F' z := by
  have : ∀ c, algebraMap F E c ∈ algebraicClosure F' E := fun c => by
    obtain ⟨c', hc⟩ := h ⟨c, rfl⟩
    exact hc ▸ (algebraicClosure F' E).algebraMap_mem c'
  let _ : Algebra F (algebraicClosure F' E) := ((algebraMap F E).codRestrict _ this).toAlgebra
  have : IsScalarTower F (algebraicClosure F' E) E := .of_algebraMap_eq fun _ => rfl
  exact (hz.tower_top (algebraicClosure F' E)).restrictScalars F'

theorem is_algebraic_of_algebraic_elements {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {z : E} (hz : IsAlgebraic F z) : IsAlgebraic F' z :=
  (is_algebraic_of_range_subset (F' := algebraicClosure F' E) (by
    rintro _ ⟨c, rfl⟩
    exact ⟨⟨_, mem_algebraicClosure_iff.2 (h c)⟩, rfl⟩) hz).restrictScalars F'

theorem is_algebraic_adjoin_of_algebraic_elements {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {S : Set E} (hS : ∀ z ∈ S, IsAlgebraic F' z) {z : E} (hz : z ∈ adjoin F S) : IsAlgebraic F' z := by
  rw [← mem_algebraicClosure_iff]
  refine (Subfield.closure_le (t := (algebraicClosure F' E).toSubfield)).2 ?_ hz
  rintro _ (⟨c, rfl⟩ | hc)
  · exact mem_algebraicClosure_iff.2 (h c)
  · exact mem_algebraicClosure_iff.2 (hS _ hc)

theorem is_algebraic_intermediate_field {N : IntermediateField F E} {z : E} (hz : z ∈ N) : IsAlgebraic N z :=
  isAlgebraic_algebraMap (⟨z, hz⟩ : N)

theorem valuation_trivial_on_base_valuation_implication_chain_2.valuation_transfer_range_subset {F' : Type} [Field F'] [Algebra F' E] {v : Valuation E ℝ≥0} (frame_derivative_formula : valuation_trivial_on_base_valuation_implication_chain_2 F' v)
    (h : range (algebraMap F E) ⊆ range (algebraMap F' E)) : valuation_trivial_on_base_valuation_implication_chain_2 F v := fun c hc => by
  obtain ⟨c', e⟩ := h ⟨c, rfl⟩
  rw [← e]
  exact frame_derivative_formula c' fun h0 => hc (by rw [h0, map_zero, eq_comm, map_eq_zero] at e; exact e)

theorem alg_indep_finite_dim.finrank_ge_one {σ : Type} {x : σ → E} (h : alg_indep_finite_dim F x) : 0 < degree_2 F x :=
  have := h.fin
  finrank_pos

theorem alg_indep_finite_dim.sigma_tendsto_at_top {m : ℕ} {x : Fin m → E} (h : alg_indep_finite_dim F x) [DecidableEq E] : adjoin_is_algebraic_valuation_implication_chain_2 F (Finset.univ.image x) := by
  have := h.fin
  rw [adjoin_is_algebraic_valuation_implication_chain_2, Finset.coe_image, Finset.coe_univ, image_univ]
  infer_instance

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
