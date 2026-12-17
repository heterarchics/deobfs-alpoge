module

public import Proofs.probabilistic_independence_bounds_5
public import Proofs.renaming_dependent_functions

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

theorem disjoint_extension_existence {σ : Type} [DecidableEq σ] (s : Finset σ) (E : σ → Finset pair_index_type_entropy_decomposition_determinant) (V : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ (g : σ → equiv_relabeling_as_monodromy_matrix) (J : σ → Finset pair_index_type_entropy_decomposition_determinant), (∀ i ∈ s, related_by_perm_on_finset (g i) (E i) (J i) ∧ Disjoint (J i) (E i ∪ V)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (J i) (J j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨g, J, gj_nonneg, left_kernel_of_one_minus_eps⟩ := ih
    obtain ⟨g', J', hJ', hex⟩ := exists_disjoint_extension (E a) (V ∪ s.biUnion J)
    refine ⟨Function.update g a g', Function.update J a J', ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Function.update_self]
        exact ⟨hex, Finset.disjoint_union_right.mpr ⟨(Finset.disjoint_union_right.mp hJ').1,
          (Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).1⟩⟩
      · have hia : i ≠ a := fun h => ha (h ▸ hi)
        simp only [Function.update_of_ne hia]
        exact gj_nonneg i hi
    · have key : ∀ j ∈ s, Disjoint J' (J j) := fun j hj =>
        ((Finset.disjoint_union_right.mp (Finset.disjoint_union_right.mp hJ').2).2).mono_right
          (Finset.subset_biUnion_of_mem J hj)
      intro i hi j hj hij
      by_cases hia : i = a <;> by_cases h_val_lt_one_2 : j = a
      · exact absurd (hia.trans h_val_lt_one_2.symm) hij
      · subst hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left h_val_lt_one_2
        simp only [Function.update_self, Function.update_of_ne h_val_lt_one_2]
        exact key j hj'
      · subst h_val_lt_one_2
        have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        simp only [Function.update_self, Function.update_of_ne hia]
        exact (key i hi').symm
      · have hi' : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
        have hj' : j ∈ s := (Finset.mem_insert.mp hj).resolve_left h_val_lt_one_2
        simp only [Function.update_of_ne hia, Function.update_of_ne h_val_lt_one_2]
        exact left_kernel_of_one_minus_eps i hi' j hj' hij

end additive_combinatorics_sieve
