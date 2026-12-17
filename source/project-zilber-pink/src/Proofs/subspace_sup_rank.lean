module
public import Proofs.submodule_rank_invariance
import Proofs.pi_map_submodule_rank
import Proofs.submodule_convolution_bound

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant
namespace supremum_rank_additivity

section Lattice
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

theorem equiv_reindex_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (x : α → M.W) :
    multiplicative_action_instance M.W (equivalence_permutation_matrix K e) x = x ∘ e.symm := by
  funext k
  rw [mulVec_apply_x, Finset.sum_eq_single (e.symm k)]
  · simp [equivalence_permutation_matrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [equivalence_permutation_matrix, this]
  · simp

theorem reindex_map_sup_is_sup {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (e : α ≃ β) (U : β → M.Sub Unit) :
    (matrix_step_filtration_foundations.singletons_iInf (U ∘ e)).map (equivalence_permutation_matrix K e) = matrix_step_filtration_foundations.singletons_iInf U := by
  ext y
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matrix_step_filtration_foundations.pi_mem_iff_forall]
  constructor
  · rintro ⟨x, hx, rfl⟩ j
    rw [matrix_step_filtration_foundations.pi_mem_iff_forall] at hx
    have := hx (e.symm j)
    simpa [equiv_reindex_apply] using this
  · intro hy
    refine ⟨y ∘ e, ?_, ?_⟩
    · rw [matrix_step_filtration_foundations.pi_mem_iff_forall]
      intro a
      simpa using hy (e a)
    · rw [equiv_reindex_apply]
      funext k
      simp

theorem sup_of_sum_elim {α β : Type} [Fintype α] [Fintype β] (U : α → M.Sub Unit) (V : β → M.Sub Unit) :
    matrix_step_filtration_foundations.singletons_iInf (Sum.elim U V) = (matrix_step_filtration_foundations.singletons_iInf U).sum_submodule (matrix_step_filtration_foundations.singletons_iInf V) := by
  ext x
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup, matrix_step_filtration_foundations.pi_mem_iff_forall, matrix_step_filtration_foundations.pi_mem_iff_forall]
  constructor
  · intro h
    exact ⟨fun a => h (.inl a), fun b => h (.inr b)⟩
  · rintro ⟨h, h'⟩ (a | b)
    · exact h a
    · exact h' b

theorem sup_of_unit_is_value (V : Unit → M.Sub Unit) : matrix_step_filtration_foundations.singletons_iInf V = V () := by
  ext x
  rw [matrix_step_filtration_foundations.pi_mem_iff_forall]
  constructor
  · intro h
    have hx : (fun _ : Unit => x ()) = x := by funext u; rfl
    simpa [hx] using h ()
  · intro h u
    have hx : (fun _ : Unit => x u) = x := by funext v; rfl
    rw [hx]
    exact h

theorem sup_of_empty_is_bot {α : Type} [Fintype α] [IsEmpty α] (U : α → M.Sub Unit) : matrix_step_filtration_foundations.singletons_iInf U = ⊥ := by
  ext x
  have hx : x = 0 := funext fun a => isEmptyElim a
  subst hx
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, iff_true]
  exact Submodule.zero_mem _

end Lattice

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem of_pi_x {α : Type} [Fintype α] (U : α → h.W.M.Sub Unit) (hU : ∀ j, h.W.sub_module_closure_inductive (U j)) :
    h.W.sub_module_closure_inductive (matrix_step_filtration_foundations.singletons_iInf U) :=
  matrix_step_filtration_foundations.tensor_product_vandermonde_submodule.fintype_submodule_property hU

theorem rank_of_bot_is_zero_supremum_rank_additivity {α : Type} [Fintype α] : h.normalized_degree (⊥ : h.W.M.Sub α) = 0 := by
  unfold Ext.normalized_degree
  rw [map_bot, h.deg.algebraic_independence_from_number_field, zero_div]

def sup_additive_property (α : Type) [Fintype α] : Prop :=
  ∀ U : α → h.W.M.Sub Unit, (∀ j, h.W.sub_module_closure_inductive (U j)) → h.normalized_degree (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, h.normalized_degree (U j)

theorem sup_additive_empty {α : Type} [Fintype α] [IsEmpty α] : sup_additive_property h α := by
  intro U _
  rw [sup_of_empty_is_bot, rank_of_bot_is_zero_supremum_rank_additivity, Finset.univ_eq_empty, Finset.sum_empty]

theorem sup_additive_unit : sup_additive_property h Unit := by
  intro U _
  rw [sup_of_unit_is_value, Fintype.sum_unique]

theorem sup_additive_sum {α β : Type} [Fintype α] [Fintype β] (ha : sup_additive_property h α) (hb : sup_additive_property h β) :
    sup_additive_property h (α ⊕ β) := by
  intro U hU
  have hw1 := of_pi_x h (U ∘ Sum.inl) fun j => hU _
  have exists_lift_with_decomposition := of_pi_x h (U ∘ Sum.inr) fun j => hU _
  calc h.normalized_degree (matrix_step_filtration_foundations.singletons_iInf U) = h.normalized_degree ((matrix_step_filtration_foundations.singletons_iInf (U ∘ Sum.inl)).sum_submodule (matrix_step_filtration_foundations.singletons_iInf (U ∘ Sum.inr))) := by
        rw [← sup_of_sum_elim, Sum.elim_comp_inl_inr]
    _ = ∑ a, h.normalized_degree (U (.inl a)) + ∑ b, h.normalized_degree (U (.inr b)) := by
        classical
        rw [Ext.submodule_rank_additivity h _ _ hw1 exists_lift_with_decomposition, ha (U ∘ Sum.inl) fun j => hU _, hb (U ∘ Sum.inr) fun j => hU _]
        rfl
    _ = ∑ j, h.normalized_degree (U j) := (Fintype.sum_sum_type fun j => h.normalized_degree (U j)).symm

theorem sup_additive_property_transports_across_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (ha : sup_additive_property h α) :
    sup_additive_property h β := by
  intro U hU
  classical
  have hw := of_pi_x h (U ∘ e) fun j => hU _
  calc h.normalized_degree (matrix_step_filtration_foundations.singletons_iInf U) = h.normalized_degree ((matrix_step_filtration_foundations.singletons_iInf (U ∘ e)).map (equivalence_permutation_matrix L e)) := by rw [reindex_map_sup_is_sup]
    _ = h.normalized_degree (matrix_step_filtration_foundations.singletons_iInf (U ∘ e)) := Ext.submodule_rank_map_invariant h e _ hw
    _ = ∑ a, h.normalized_degree (U (e a)) := ha (U ∘ e) fun j => hU _
    _ = ∑ b, h.normalized_degree (U b) := Equiv.sum_comp e (fun b => h.normalized_degree (U b))

theorem sup_additive_property_holds_for_fin : ∀ n : ℕ, sup_additive_property h (Fin n)
  | 0 => sup_additive_empty h
  | n + 1 => sup_additive_property_transports_across_equiv h ((Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm)
      (sup_additive_sum h (sup_additive_property_holds_for_fin n) (sup_additive_unit h))

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem height_sup_additivity_supremum_rank_additivity (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.sub_module_closure_inductive (U j)) :
    h.normalized_degree (matrix_step_filtration_foundations.singletons_iInf U) = ∑ j, h.normalized_degree (U j) :=
  sup_additive_property_transports_across_equiv h (Fintype.equivFin κ).symm (sup_additive_property_holds_for_fin h _) U hU

end supremum_rank_additivity
end additive_combinatorics_sieve.Field
