module
public import Proofs.alg_indep_transfer

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
open MvPolynomial bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.recursive_height_bound_chain

private theorem not_algebraic_independent_from_condition {e : ℕ} {σ K : Type} [Field K] [CharZero K] {t : σ → K}
    (h : bounded_algebraic_dependence e t) : ¬ AlgebraicIndependent ℚ t := by
  obtain ⟨H, hH, -, he⟩ := h
  intro hind
  have morphism_evaluation_at_points : AlgebraicIndependent ℤ t := hind.restrictScalars (Int.cast_injective (α := ℚ))
  exact hH (morphism_evaluation_at_points (by rw [he, map_zero]))

private theorem option_elim_composition_identity (X : filtration_data_structure_submodule_filtration_floor_decomposition) (k : X.γ) :
    (fun o : Option (Fin X.m ⊕ Fin X.s) => o.elim (X.c k) X.y) =
      Sum.elim X.T (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ∘
        fun o => o.elim (Sum.inr none) (Sum.elim (fun i => Sum.inr (some i)) Sum.inl) := by
  funext o
  rcases o with _ | _ | _ <;> rfl

theorem algebraic_generators_property_holds : algebraic_generators_property := by
  intro X g hX k
  by_contra pred_trace
  have hy : AlgebraicIndependent ℚ X.y := hX.indep
  have hcj : AlgebraicIndependent ℚ (X.c ∘ X.j) := hy.comp Sum.inl Sum.inl_injective
  have h_trace_eq_rank : Transcendental (Algebra.adjoin ℚ (Set.range (X.c ∘ X.j))) (X.c k) :=
    Transcendental.of_tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _) pred_trace
  have hu := (AlgebraicIndependent.option_iff (x := X.c ∘ X.j) (a := X.c k)).2 ⟨hcj, h_trace_eq_rank⟩
  have hmem : ∀ x ∈ Set.range (X.c ∘ X.j) ∪ {X.c k}, x ∈ X.κ := by
    rw [hX.base]
    rintro _ (⟨i, rfl⟩ | h)
    · exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    · rw [Set.mem_singleton_iff.1 h]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hrange : Set.range (fun o : Option (Fin X.m) => o.elim (X.c k) (X.c ∘ X.j)) ⊆
      Set.range (algebraMap X.κ X.K) := by
    rintro _ ⟨o, rfl⟩
    refine ⟨⟨_, hmem _ ?_⟩, rfl⟩
    rcases o with _ | i
    · exact Or.inr rfl
    · exact Or.inl ⟨i, rfl⟩
  have cubic_diophantine_bound_for_helper_fn := hu.sumElim_of_tower hrange X.basis.1
  have hH : bounded_dependence_with_constant g X.y (X.c k) := hX.size.1 k
  apply not_algebraic_independent_from_condition hH
  rw [option_elim_composition_identity]
  refine cubic_diophantine_bound_for_helper_fn.comp _ ?_
  rintro (_ | _ | _) (_ | _ | _) h <;> simp_all

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.algebraic_independence_transfer_2
