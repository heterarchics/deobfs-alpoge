import Proofs.iterated_adjoin_algebraicity

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal

variable {F M E : Type} [Field F] [Field M] [Field E] [Algebra F M] [Algebra F E]

theorem algebraic_transitivity_valuation_implication_chain_2 {F' : Type} [Field F'] [Algebra F' E] (h : ∀ c, IsAlgebraic F' (algebraMap F E c))
    {S : Set E} (hS : ∀ z ∈ S, IsAlgebraic F' z) {z : E} (hz : IsAlgebraic (adjoin F S) z) : IsAlgebraic F' z :=
  is_algebraic_of_algebraic_elements (fun c => is_algebraic_adjoin_of_algebraic_elements h hS c.2) hz

theorem adjoin_image_under_ring_hom (f : M →ₐ[F] E) {S : Set M} {z : M} (hz : z ∈ adjoin F S) : f z ∈ adjoin F (f '' S) := by
  rw [← adjoin_map]
  exact ⟨z, hz, rfl⟩

theorem alg_hom_preserves_algebraic (f : M →ₐ[F] E) {S : Set M} {z : M} (hz : IsAlgebraic (adjoin F S) z) :
    IsAlgebraic (adjoin F (f '' S)) (f z) :=
  hz.ringHom_of_comp_eq (((f : M →+* E).comp (algebraMap (adjoin F S) M)).codRestrict (adjoin F (f '' S))
    fun c => adjoin_image_under_ring_hom f c.2) (f : M →+* E) (RingHom.injective _) rfl

theorem algebraic_subset_monotone {S T : Set E} (h : S ⊆ T) {z : E} (hz : IsAlgebraic (adjoin F S) z) : IsAlgebraic (adjoin F T) z :=
  is_algebraic_of_algebraic_elements (fun c => is_algebraic_intermediate_field (adjoin.mono F S T h c.2)) hz

theorem option_elim_range {σ : Type} (u : E) (z : σ → E) : range (fun o : Option σ => o.elim u z) = range z ∪ {u} := by
  ext w
  simp [Option.exists, eq_comm]

theorem alg_indep_extend_by_transcendental {σ : Type} {z : σ → E} (hz : AlgebraicIndependent F z) {u : E}
    (hu : ¬IsAlgebraic (adjoin F (range z)) u) : AlgebraicIndependent F fun o : Option σ => o.elim u z :=
  (hz.option_iff_transcendental u).2 (IntermediateField.transcendental_adjoin_iff.1 hu)

theorem linear_independence_of_transcendental_pair {σ τ : Type} {x : σ → E} {y : τ → E} (hx : AlgebraicIndependent F x)
    (hy : AlgebraicIndependent (adjoin F (range x)) y) : AlgebraicIndependent F (Sum.elim x y) := by
  convert (hx.sumElim (algebraicIndependent_adjoin_iff.1 hy)).comp Sum.swap Sum.swap_leftInverse.injective using 1
  funext p
  cases p <;> rfl

theorem alg_indep_finite_dim.residue_field_morphism {σ : Type} {x : σ → M} (h : alg_indep_finite_dim F x) (z : M) : IsAlgebraic (adjoin F (range x)) z :=
  have := h.fin
  Algebra.IsAlgebraic.isAlgebraic z

theorem finite_dim_of_alg_indep_gen {S : Set E} (hS : S.Finite) (top : adjoin F S = ⊤) (h : ∀ z ∈ S, IsAlgebraic F z) :
    FiniteDimensional F E := by
  have := hS.to_subtype
  have := finiteDimensional_adjoin fun z hz => (h z hz).isIntegral
  rw [top] at this
  exact topEquiv.toLinearEquiv.finiteDimensional

theorem alg_indep_finite_dim.eval_term {σ : Type} {x : σ → M} (h : alg_indep_finite_dim F x) : ∃ T : Finset M, adjoin F (range x ∪ T) = ⊤ := by
  have := h.fin
  obtain ⟨T, hT⟩ := IntermediateField.fg_of_noetherian (⊤ : IntermediateField (adjoin F (range x)) M)
  exact ⟨T, eq_top_iff.2 fun z _ => (adjoin_adjoin_eq_adjoin_union _ _ z).1 (hT ▸ mem_top)⟩

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
