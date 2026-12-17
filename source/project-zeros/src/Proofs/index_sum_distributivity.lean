module
public import Proofs.galois_filtration_extension
public import Proofs.basis_matrix_lift_properties
public import Proofs.submodule_pow_filtration
public import Proofs.matrix_map_submodule_elimination
public import Proofs.submodule_coloring_predicate
public import Proofs.matrix_submodule_rank_2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace index_distributivity_and_basis_change


theorem equiv_index_product_is_one {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    equivalence_permutation_matrix ℚ f * equivalence_permutation_matrix ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, equivalence_permutation_matrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section lifted_state
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem index_sum_inl_prod_distrib : basis_matrix_lift b (ite_choice L (Sum.inl : κ → κ ⊕ κ')) =
    ite_choice ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply]
    · simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix]
  · intro x _ hx
    simp [ite_choice, hx]
  · simp

theorem index_sum_inr_prod_distrib : basis_matrix_lift b (ite_choice L (Sum.inr : κ' → κ ⊕ κ')) =
    ite_choice ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [basis_matrix_lift, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply]
  · intro x _ hx
    simp [ite_choice, hx]
  · simp

end lifted_state

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equiv_sup_decomposition (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.sum_submodule S') =
      matroid_structure_entropy_decomposition_determinant_3.equiv_index (Equiv.sumProdDistrib κ κ' h.D).symm (matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties (h.e κ S) (h.e κ' S')) := by
  dsimp only [matroid_structure_entropy_decomposition_determinant_3.equiv_index, matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (s := equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using equiv_index_product_is_one (Equiv.sumProdDistrib κ κ' h.D).symm)
      (equiv_index_product_is_one (Equiv.sumProdDistrib κ κ' h.D)),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, map_inf, h.filter_extension, h.filter_extension, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, index_sum_inl_prod_distrib, index_sum_inr_prod_distrib]


theorem basis_matrix_submatrix_compat {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ (𝓞 L)) {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι (𝓞 L)) :
    basis_matrix_lift ω (matrix_submodule_construction.matrix_row_entry t) =
      (matrix_submodule_construction.matrix_row_entry (basis_matrix_lift ω t)).submatrix id (Equiv.sumProdDistrib ι κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · simp [basis_matrix_lift, matrix_submodule_construction.matrix_row_entry]
  · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
      first
        | simp [basis_matrix_lift, matrix_submodule_construction.matrix_row_entry, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
        | simp [basis_matrix_lift, matrix_submodule_construction.matrix_row_entry, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
        | simp [basis_matrix_lift, matrix_submodule_construction.matrix_row_entry, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
        | simp [basis_matrix_lift, matrix_submodule_construction.matrix_row_entry, Matrix.one_apply, Finsupp.single_apply]

theorem e_top_sum_distributivity (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') ((⊤ : h.W.M.Sub κ).sum_submodule S') =
      matroid_structure_entropy_decomposition_determinant_3.equiv_index (Equiv.sumProdDistrib κ κ' h.D).symm (matroid_structure_entropy_decomposition_determinant_3.add_bounded_sub_properties ⊤ (h.e κ' S')) := by
  rw [equiv_sup_decomposition, map_top]

end index_distributivity_and_basis_change

end additive_combinatorics_sieve.Field
