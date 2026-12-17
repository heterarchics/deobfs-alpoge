module

public import Proofs.witt_vector_shift
public import Proofs.family_renaming_embedding
public import Proofs.zeta_measure_existence
public import Proofs.asymptotic_relation_properties
public import Proofs.zmod_gauss_sum_decomposition_2
public import Proofs.character_orthogonality
public import Proofs.renaming_agreement_properties

@[expose] public section

noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.probabilistic_independence_bounds

namespace renaming_independence

theorem exists_new_index_pair (p m : ℕ) (ι : ℕ ↪ ℕ) (L : Finset ℕ) (I : Finset pair_index_type_entropy_decomposition_determinant) :
    ∃ i ∉ L, combined_selection p m ι i ∉ I := by
  have fin : ((L : Set ℕ) ∪ (fun l => combined_selection p m ι l) ⁻¹' (I : Set pair_index_type_entropy_decomposition_determinant)).Finite :=
    L.finite_toSet.union (I.finite_toSet.preimage fun a _ b _ e => ι.injective (index_pairing_independence.index_split_injective.1 e))
  obtain ⟨i, hi⟩ := fin.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Set.mem_preimage, not_or] at hi
  exact ⟨i, hi.1, hi.2⟩

theorem renaming_fixes_independent_renaming_independence {Γ : Type} {h : equiv_relabeling_as_monodromy_matrix} {I J : Finset pair_index_type_entropy_decomposition_determinant} (hI : Renaming h.1 I) (hd : Disjoint J I)
    {Z : product_finite_type → Γ} (one_point_weighted_sum_probabilistic_independence_bounds : DependsOn Z (J : Set pair_index_type_entropy_decomposition_determinant)) : loc_action h Z = Z := by
  have symm := (kernel_distance_bounds.renaming_iff_fixed_and_preserves_agreement.1 (renaming_permutation_actions.rename_symm_is_renaming hI)).1
  refine funext fun ω => one_point_weighted_sum_probabilistic_independence_bounds fun n hn => symm ω n ?_
  exact Finset.disjoint_left.1 hd hn

end renaming_independence

open renaming_independence in
theorem fixed_point_outside_finite_set : renaming_independence := by
  intro p _ _ W m ι h L
  obtain ⟨I, hI⟩ := h.2
  obtain ⟨i, ik_le_jk_plus_lk, h_upper_bound_16⟩ := exists_new_index_pair p m ι L I
  have hd : Disjoint {combined_selection p m ι i} I := Finset.disjoint_singleton_left.2 h_upper_bound_16
  refine ⟨i, ik_le_jk_plus_lk, renaming_fixes_independent_renaming_independence hI hd (dep_on_indexed_element (Finset.mem_singleton_self _)), fun x hx => ?_⟩
  exact hx h I hI hd

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
