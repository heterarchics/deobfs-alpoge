module
public import Proofs.galois_lattice_correspondence
public import Proofs.basis_matrix_lift_properties

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace submodule_index_map

theorem sub_module_map_block_diagonal_submodule_index_map {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4 R} {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι']
    [Fintype κ] [Fintype κ'] (t : Matrix κ ι R) (u : Matrix κ' ι' R) (A : M.Sub ι) (B : M.Sub ι') :
    (A.sum_submodule B).map (Matrix.fromBlocks t 0 0 u) = (A.map t).sum_submodule (B.map u) := by
  ext y
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨⟨_, hx1, ?_⟩, ⟨_, hx2, ?_⟩⟩
    · funext k
      rw [block_diag_matrix_vec]
      simp only [Sum.elim_inl, graded_map_preserves_zero, Pi.add_apply, Pi.zero_apply, add_zero]
    · funext k
      rw [block_diag_matrix_vec]
      simp only [Sum.elim_inr, graded_map_preserves_zero, Pi.add_apply, Pi.zero_apply, zero_add]
  · rintro ⟨⟨a, ha, hay⟩, ⟨c, hc, h_smul_eq⟩⟩
    refine ⟨Sum.elim a c, ⟨ha, hc⟩, ?_⟩
    funext k
    cases k with
    | inl k =>
      rw [block_diag_matrix_vec]
      simp only [Sum.elim_inl, graded_map_preserves_zero, Pi.add_apply, Pi.zero_apply, add_zero]
      exact congrFun hay k
    | inr k =>
      rw [block_diag_matrix_vec]
      simp only [Sum.elim_inr, graded_map_preserves_zero, Pi.add_apply, Pi.zero_apply, zero_add]
      exact congrFun h_smul_eq k

theorem change_ring_map_index (K : Type) [CommRing K] {κ ι : Type} (f : κ → ι) : matrix_map_int_to_ring K (ite_choice ℤ f) = ite_choice K f := by
  ext k i
  simp only [matrix_map_int_to_ring, ite_choice, Matrix.map_apply]
  split_ifs <;> simp

theorem reindex_map_commutes {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (b : Module.Basis D ℚ L) {κ ι : Type} (f : κ → ι) : at_4 b (ite_choice L f) = ite_choice ℚ (Prod.map f id) := by
  ext p q
  simp only [at_4, ite_choice]
  by_cases h1 : q.1 = f p.1 <;> by_cases h2 : q.2 = p.2 <;>
    simp [h1, h2, Prod.ext_iff, Finsupp.single_apply]

theorem red_commutes_with_index_map (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (f : κ ≃ ι) (Z : A.M.Sub ι) :
    A.red P (Z.map (ite_choice ℚ f)) = (A.red P Z).map (ite_choice _ f) := by
  have h1 := (A.image_map_matrix_compatibility P (ite_choice ℤ f) Z).1
  have h2 := (A.image_map_matrix_compatibility P (ite_choice ℤ f.symm) (Z.map (ite_choice ℚ f))).1
  simp only [change_ring_map_index] at h1 h2
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, diagonal_matrix_mul, Equiv.self_comp_symm, diagonal_matrix_id, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at h2
  refine le_antisymm ?_ h1
  have h3 := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono (ite_choice _ f) h2
  rwa [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, diagonal_matrix_mul, Equiv.symm_comp_self, diagonal_matrix_id, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at h3

end submodule_index_map

namespace filter_extension_data
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : matroid_structure_entropy_decomposition_determinant_3} (proj_omega_action : filter_extension_data L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* algebraic_closure_zmod P)

theorem e_sum_distrib {κ' : Type} [Fintype κ'] [DecidableEq κ'] (S : proj_omega_action.W.M.Sub κ) (S' : proj_omega_action.W.M.Sub κ') :
    proj_omega_action.e (κ ⊕ κ') (S.sum_submodule S') =
      ((proj_omega_action.e κ S).sum_submodule (proj_omega_action.e κ' S')).map (ite_choice ℚ (Equiv.sumProdDistrib κ κ' D)) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (s := ite_choice ℚ (Equiv.sumProdDistrib κ κ' D).symm)
    (by rw [diagonal_matrix_mul, Equiv.symm_comp_self, diagonal_matrix_id])
    (by rw [diagonal_matrix_mul, Equiv.self_comp_symm, diagonal_matrix_id])]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, map_inf, proj_omega_action.filter_extension, proj_omega_action.filter_extension, submodule_index_map.reindex_map_commutes, submodule_index_map.reindex_map_commutes]
  ext x
  simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup]
  exact Iff.rfl

theorem transition_matrix_sum_distrib {κ' : Type} [Fintype κ'] [DecidableEq κ'] :
    basis_ring_hom_matrix ω ι (κ ⊕ κ') * ite_choice (algebraic_closure_zmod P) (Equiv.sumProdDistrib κ κ' D) =
      Matrix.fromBlocks (basis_ring_hom_matrix ω ι κ) 0 0 (basis_ring_hom_matrix ω ι κ') := by
  ext i q
  rw [Matrix.mul_apply, Finset.sum_eq_single ((Equiv.sumProdDistrib κ κ' D).symm q)]
  · simp only [ite_choice, Equiv.apply_symm_apply, if_true, mul_one]
    rcases i with k | k <;> rcases q with ⟨k', d⟩ | ⟨k', d⟩ <;>
      simp [basis_ring_hom_matrix, Matrix.fromBlocks]
  · intro p _ hp
    simp only [ite_choice]
    rw [if_neg, mul_zero]
    intro h
    exact hp (by rw [h, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem sum_distrib (hb : ∀ j, b j = (ω j : L)) {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (S : proj_omega_action.W.M.Sub κ) (S' : proj_omega_action.W.M.Sub κ') :
    proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι (S.sum_submodule S') = (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S).sum_submodule (proj_omega_action.reduce_submodule_mod_p_field_valuation_galois ω ι S') := by
  simp only [filter_extension_data.reduce_submodule_mod_p_field_valuation_galois]
  rw [proj_omega_action.e_sum_distrib S S', submodule_index_map.red_commutes_with_index_map, A.dual_map_preserves_submodule_join, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, transition_matrix_sum_distrib ω ι,
    submodule_index_map.sub_module_map_block_diagonal_submodule_index_map]

end filter_extension_data

end additive_combinatorics_sieve.Field
