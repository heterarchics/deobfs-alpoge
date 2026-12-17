import Proofs.transcendence_degree_height_bounds

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.morphism_structure_transfer

open scoped Classical

variable {P P' : Type} [has_nat_size P] [has_nat_size P'] {V : P → Type} {V' : P' → Type}

def reindex_chain {ρ : P' → P} (h : admissible_growth ρ) (e : ∀ π, V (ρ π) → V' π) : Hom ((reduction_problem_data.lift_to_extended_index P').color_count V') ((reduction_problem_data.lift_to_extended_index P).color_count V) :=
  ⟨ρ, h, fun {π} x => (x.1, x.2 ∘ e π), fun π => Sum.map id (e π), fun π x y r => ⟨trivial, by
    have := r.2
    show x.2 ∘ e π = _
    rw [this]
    rfl⟩⟩

theorem pullback_preserves_structure_morphism_structure_transfer {R} (d : bundle_section_predicate V R) {ρ : P' → P} (h : admissible_growth ρ) (e : ∀ π, V (ρ π) → V' π) :
    bundle_section_predicate V' fun π y => R (ρ π) (y ∘ e π) := norm_decomposition.pull d (reindex_chain h e)

theorem evaluation_identity_morphism_structure_transfer (D : forcing_relation_axioms) (T : definable_complex_functions_axioms) {V' : P → Type} {φ} (h : polynomial_data_structure V φ) (e : ∀ π, V π → V' π)
    (c : ∀ π, V' π) : bundle_section_predicate V' fun π y => y (c π) = φ π ⟨ℂ, y ∘ e π, .trivial⟩ :=
  T.eq ((D.var (Γ := reduction_problem_data.lift_to_extended_index P) V').forget_2 (.id_2 _) c) (h.cutoff_function_def.pull (reindex_chain .id' e))

theorem structure_preservation_under_morphism_morphism_structure_transfer (D : forcing_relation_axioms) {R} (d : bundle_section_predicate V R) {Γ : reduction_problem_data} {ρ : Γ.P → P} (h : admissible_growth ρ) {a}
    (ha : is_section_with_fiber Γ (fun π => V (ρ π)) a) : norm_decomposition Γ fun π x => R (ρ π) (a π x) :=
  D.subst (R := fun π _ y => R (ρ π) y) (norm_decomposition.pull d (Hom.color_count (Γ := reduction_problem_data.lift_to_extended_index P)
    ⟨ρ, h, fun _ => PUnit.unit, fun _ e => e.elim, fun _ _ _ _ => trivial⟩ V)) ha

theorem ideal_structure_transfer (D : forcing_relation_axioms) (T : definable_complex_functions_axioms) {R} (d : bundle_section_predicate V R) {I S} (h : indexed_compatible_family V I S) :
    bundle_section_predicate I fun π s => ∃ x, R π x ∧ ∀ i, s i = S π ⟨ℂ, x, .trivial⟩ i := by
  have g : bundle_section_predicate (fun p : Σ π, I π => V p.1 ⊕ I p.1) fun p y =>
      y (.inr p.2) = S p.1 ⟨ℂ, y ∘ .inl, .trivial⟩ p.2 :=
    evaluation_identity_morphism_structure_transfer D T (V' := fun p : Σ π, I π => V p.1 ⊕ I p.1) h.2 (fun _ => Sum.inl) fun p => Sum.inr p.2
  have g' : bundle_section_predicate (fun π => V π ⊕ I π) fun π y => ∀ i, y (.inr i) = S π ⟨ℂ, y ∘ .inl, .trivial⟩ i :=
    D.h_defs_field (Γ := (reduction_problem_data.lift_to_extended_index P).color_count fun π => V π ⊕ I π) h.1 fun Γ' ρ j =>
      norm_decomposition.pull (Γ := ((reduction_problem_data.lift_to_extended_index P).color_count fun π => V π ⊕ I π).top_index I) g (ρ.toconfiguration_type_transcendence_size_parameter_2 j)
  refine D.h_congr_2 (Γ := (reduction_problem_data.lift_to_extended_index P).color_count I) fun Γ' ρ a ha => D.and (structure_preservation_under_morphism_morphism_structure_transfer D d ρ.chain_from_atTop_convergence ha) ?_
  exact structure_preservation_under_morphism_morphism_structure_transfer D g' ρ.chain_from_atTop_convergence (T.elim ha ((D.var (Γ := reduction_problem_data.lift_to_extended_index P) I).pull ρ))

theorem map {I S} (h : indexed_compatible_family V I S) (π : P) {k k' : Type} [Field k] [Field k'] (σ : k →+* k') (y : V π → k) (v v')
    (i : I π) : S π ⟨k', σ ∘ y, v'⟩ i = σ (S π ⟨k, y, v⟩ i) := h.2.map ⟨π, i⟩ ⟨k, y, v⟩ ⟨k', σ ∘ y, v'⟩ σ rfl

theorem algebraic_independent_cons {I S} (h : indexed_compatible_family V I S) (π : P) {k : Type} [Field k] (y : V π → k) (v v') (i : I π) :
    (show k from S π ⟨k, y, v'⟩ i) = S π ⟨k, y, v⟩ i := map h π (RingHom.id k) y v v' i

end bounded_height_framework.algebraic_independence_bounding.morphism_structure_transfer
