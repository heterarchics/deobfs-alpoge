module
public import Proofs.tensor_galois_repr_matrix
public import Proofs.basis_matrix_lift_properties
public import Proofs.entropy_degree_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace reindex_equiv_sum_distrib

section section_block_4
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

theorem reindex_map_commutes {κ ι : Type} (f : κ → ι) : at_4 b (ite_choice L f) = ite_choice ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [at_4, ite_choice, hi, hc, Finsupp.single_apply]

theorem equiv_inverse_relation (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : equivalence_permutation_matrix R e = ite_choice R e.symm := by
  ext k i
  unfold equivalence_permutation_matrix ite_choice
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end section_block_4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem card_D_pos : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem equiv_sup_decomposition (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.sum_submodule S') =
      matroid_structure_entropy_decomposition_determinant_3.perm_2 (Equiv.sumProdDistrib κ κ' h.D).symm (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (h.e κ S) (h.e κ' S')) := by
  have height_one_spectrum_of_maximal : ite_choice ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) * ite_choice ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm = 1 := by
    rw [diagonal_matrix_mul, show (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D)) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).symm_apply_apply, diagonal_matrix_id]
  have hst : ite_choice ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm * ite_choice ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) = 1 := by
    rw [diagonal_matrix_mul, show (⇑(Equiv.sumProdDistrib κ κ' h.D) ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).apply_symm_apply, diagonal_matrix_id]
  have h1 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inl : κ × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inl id := by
    funext x; rfl
  have h2 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inr : κ' × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inr id := by
    funext x; rfl
  show _ = matroid_structure_entropy_decomposition_determinant_4.Sub.map (equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' h.D).symm) (matroid_structure_entropy_decomposition_determinant_4.Sub.sum_submodule (h.e κ S) (h.e κ' S'))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr S S', map_inf, h.filter_extension, h.filter_extension, reindex_map_commutes, reindex_map_commutes, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr (h.e κ S),
    equiv_inverse_relation, Equiv.symm_symm, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 height_one_spectrum_of_maximal hst, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, diagonal_matrix_mul, diagonal_matrix_mul, h1, h2]

end reindex_equiv_sum_distrib

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem nonpositive_under_condition (S : h.W.M.Sub κ) (hS : h.W.sub_module_closure_inductive S) : h.normalized_degree S ≤ 0 := by
  unfold normalized_degree
  exact div_nonpos_of_nonpos_of_nonneg (h.deg.nonpos _ (h.free_implies_ext_free S hS)) (Nat.cast_nonneg _)

theorem submodule_rank_additivity (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') :
    h.normalized_degree (S.sum_submodule S') = h.normalized_degree S + h.normalized_degree S' := by
  unfold normalized_degree
  have hW := h.free_implies_ext_free S hS
  have hW' := h.free_implies_ext_free S' hS'
  rw [reindex_equiv_sum_distrib.equiv_sup_decomposition, h.deg.reindex _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.sum_submodule hW hW'), h.deg.sum_submodule _ _ hW hW', add_div]

theorem submodule_rank_map_invariant (σ : κ ≃ κ') (S : h.W.M.Sub κ) (hS : h.W.sub_module_closure_inductive S) :
    h.normalized_degree (S.map (equivalence_permutation_matrix L σ)) = h.normalized_degree S := by
  unfold normalized_degree
  have hm : at_4 h.b (equivalence_permutation_matrix L σ) = equivalence_permutation_matrix ℚ (σ.prodCongr (Equiv.refl h.D)) := by
    rw [reindex_equiv_sum_distrib.equiv_inverse_relation, reindex_equiv_sum_distrib.equiv_inverse_relation, reindex_equiv_sum_distrib.reindex_map_commutes]
    rfl
  rw [h.e_map, hm]
  congr 1
  exact h.deg.reindex _ _ (h.free_implies_ext_free S hS)

theorem submodule_rank_group_action_invariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (S : h.W.M.Sub κ) (hS : h.W.sub_module_closure_inductive S) :
    h.normalized_degree ((h.W.act.hom g).app κ S) = h.normalized_degree S := by
  unfold normalized_degree
  rw [h.equiv_invariant_under_linear_map, h.deg.act g _ (h.free_implies_ext_free S hS)]

end Ext

end additive_combinatorics_sieve.Field
