module
public import Proofs.vojta_integral_functional
public import Proofs.entropy_degree_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds.discriminant_product_coefficient_bounds
open entropy_decomposition_determinant

namespace product_swap_equivalence_and_inf_commutes

def swap_prod_assoc (κ D J : Type) : (κ × D) × J ≃ (κ × J) × D where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun q := ((q.1.1, q.2), q.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

section section_block_4
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [DecidableEq D] (b : Module.Basis D ℚ L)

theorem reindex_map_commutes {κ ι : Type} (f : κ → ι) : at_4 b (ite_choice L f) = ite_choice ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [at_4, ite_choice, hi, hc]

theorem equiv_inverse_relation (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : equivalence_permutation_matrix R e = ite_choice R e.symm := by
  ext k i
  unfold equivalence_permutation_matrix ite_choice
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end section_block_4

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem inf_commutes_with {ι κ J : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (s : Finset J)
    (X : J → h.A.M.Sub κ) : (s.inf X).preimage_2 t = s.inf fun j => (X j).preimage_2 t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.inf_insert, Finset.inf_insert, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, ih]

theorem e_of_sub_via_swap {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ) :
    h.e (κ × J) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A) = matroid_structure_entropy_decomposition_determinant_3.perm_2 (swap_prod_assoc κ h.D J) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => h.e κ (A j)) := by
  have height_one_spectrum_of_maximal : ite_choice ℚ ⇑(swap_prod_assoc κ h.D J).symm * ite_choice ℚ ⇑(swap_prod_assoc κ h.D J) = 1 := by
    rw [diagonal_matrix_mul, show (⇑(swap_prod_assoc κ h.D J) ∘ ⇑(swap_prod_assoc κ h.D J).symm) = id from
      funext (swap_prod_assoc κ h.D J).apply_symm_apply, diagonal_matrix_id]
  have hst : ite_choice ℚ ⇑(swap_prod_assoc κ h.D J) * ite_choice ℚ ⇑(swap_prod_assoc κ h.D J).symm = 1 := by
    rw [diagonal_matrix_mul, show (⇑(swap_prod_assoc κ h.D J).symm ∘ ⇑(swap_prod_assoc κ h.D J)) = id from
      funext (swap_prod_assoc κ h.D J).symm_apply_apply, diagonal_matrix_id]
  show _ = matroid_structure_entropy_decomposition_determinant_4.Sub.map (equivalence_permutation_matrix ℚ (swap_prod_assoc κ h.D J)) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun j => h.e κ (A j))
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.of_special_T A, map_finset_inf, equiv_inverse_relation, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 height_one_spectrum_of_maximal hst,
    matroid_structure_entropy_decomposition_determinant_4.Sub.of_special_T (fun j => h.e κ (A j)), inf_commutes_with]
  refine Finset.inf_congr rfl fun j _ => ?_
  show h.e (κ × J) ((A j).preimage_2 (ite_choice L fun i => (i, j))) = _
  rw [h.filter_extension, reindex_map_commutes, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, diagonal_matrix_mul]
  rfl

end product_swap_equivalence_and_inf_commutes

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

theorem sub_preserves {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.sub_module_closure_inductive (A j)) : h.W.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A) :=
  matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.iInf_mem_x hA

theorem additive_on_sub {κ J : Type} [Fintype κ] [DecidableEq κ] [Fintype J] [DecidableEq J] (A : J → h.W.M.Sub κ)
    (hA : ∀ j, h.W.sub_module_closure_inductive (A j)) : h.normalized_degree (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A) = ∑ j, h.normalized_degree (A j) := by
  have hw : ∀ j, h.A.sub_module_closure_inductive (h.e κ (A j)) := fun j => h.free_implies_ext_free (A j) (hA j)
  unfold Ext.normalized_degree
  rw [product_swap_equivalence_and_inf_commutes.e_of_sub_via_swap h.toExt A, h.deg.reindex _ _ (matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.iInf_mem_x hw), h.deg.degree_subprod_eq_sum hw, Finset.sum_div]

end additive_combinatorics_sieve.Field.field_error_bound_existence.energy_function_bounds_and_decay.reduction_valuation_and_height_bounds.discriminant_product_coefficient_bounds
