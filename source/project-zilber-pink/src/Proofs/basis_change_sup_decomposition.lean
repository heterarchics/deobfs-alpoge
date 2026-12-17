module
public import Proofs.galois_filtration_valuation_ext
public import Proofs.basis_matrix_lift_properties
public import Proofs.submodule_pow_filtration
public import Proofs.matrix_map_submodule_elimination
public import Proofs.submodule_coloring_predicate

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

namespace basis_change_and_sup_decomposition

theorem map_sup_from_cols_one {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : M.Sub ι) : (A.sum_submodule B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) = A ⊔ B := by
  rw [coeff_ratio_eq.coproduct_map_sup, matroid_structure_entropy_decomposition_determinant_4.Sub.l_modular_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp

theorem toF_to_from_cols_one {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {κ : Type} [DecidableEq κ] :
    (toF (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) : Matrix κ (κ ⊕ κ) 𝔽) =
      Matrix.fromCols (1 : Matrix κ κ 𝔽) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem basis_equiv_sup_via_to {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : finite_strict_complete_distance.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : field_bridge_data 𝔽 O M P 𝔓) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S S' : M.Sub κ) :
    B.prime_join_defect S S' = B.delta_i (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.sum_submodule S') := by
  unfold field_bridge_data.prime_join_defect field_bridge_data.delta_i field_bridge_data.graph_is_open
  rw [toF_to_from_cols_one, map_sup_from_cols_one, B.sub_module_cond, B.iso_map, OrderIso.apply_symm_apply,
    map_sup_from_cols_one]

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

section structure_morphism
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem index_sum_inl_prod_distrib : at_4 b (ite_choice L (Sum.inl : κ → κ ⊕ κ')) =
    ite_choice ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [at_4, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [at_4, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [at_4, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [at_4, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply]
    · simp [at_4, ite_choice, equivalence_permutation_matrix]
  · intro x _ hx
    simp [ite_choice, hx]
  · simp

theorem index_sum_inr_prod_distrib : at_4 b (ite_choice L (Sum.inr : κ' → κ ⊕ κ')) =
    ite_choice ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [at_4, ite_choice, equivalence_permutation_matrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [at_4, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [at_4, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [at_4, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [at_4, ite_choice, equivalence_permutation_matrix, Finsupp.single_apply]
  · intro x _ hx
    simp [ite_choice, hx]
  · simp

end structure_morphism

theorem basis_change_from_cols_one {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {κ : Type} [Fintype κ] [DecidableEq κ] :
    at_4 ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1) : Matrix κ (κ ⊕ κ) (𝓞 L)) =
      (Matrix.fromCols (1 : Matrix (κ × D) (κ × D) ℤ) 1).submatrix id (Equiv.sumProdDistrib κ κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j <;> rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
    first
          | simp [at_4, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [at_4, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [at_4, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [at_4, Matrix.one_apply, Finsupp.single_apply]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem equiv_sup_decomposition (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.sum_submodule S') =
      matroid_structure_entropy_decomposition_determinant_3.perm_2 (Equiv.sumProdDistrib κ κ' h.D).symm (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (h.e κ S) (h.e κ' S')) := by
  dsimp only [matroid_structure_entropy_decomposition_determinant_3.perm_2, matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O]
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (s := equivalence_permutation_matrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using equiv_index_product_is_one (Equiv.sumProdDistrib κ κ' h.D).symm)
      (equiv_index_product_is_one (Equiv.sumProdDistrib κ κ' h.D)),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, map_inf, h.filter_extension, h.filter_extension, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose,
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, index_sum_inl_prod_distrib, index_sum_inr_prod_distrib]

theorem to_map_ring_hom {O K : Type} [CommRing O] [CommRing K] (ι : O →+* K) {κ : Type} [DecidableEq κ] :
    ((tomain_hypotheses_bundle_automorphic_transfer_framework_2 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)).map ι : Matrix κ (κ ⊕ κ) K) =
      Matrix.fromCols (1 : Matrix κ κ K) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem sub_valuation_finite (h : masking_structure L) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : h.W.M.Sub κ)
    (hS : h.W.sub_module_closure_inductive S) (hS' : h.W.sub_module_closure_inductive S') (p : transcendental_witness L) : (h.fromBlocks_2 p).prime_join_defect S S' ≠ ∞ := by
  classical
  have hX : h.A.sub_module_closure_inductive (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (h.e κ S) (h.e κ S')) := matroid_structure_entropy_decomposition_determinant_3.good_closed_under_sum_type (h.free_implies_ext_free S hS) (h.free_implies_ext_free S' hS')
  have hfin : h.A.global_relation_ennreal (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : h.A.local_relation_at_prime p.1.P (at_4 h.ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.sum_submodule S')) =
        h.A.local_relation_at_prime p.1.P (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
          (matroid_structure_entropy_decomposition_determinant_3.finsum_is_O_of_each_is_O (h.e κ S) (h.e κ S')) := by
    rw [equiv_sup_decomposition, basis_change_from_cols_one]
    exact matroid_structure_entropy_decomposition_determinant_3.measure_submatrix_equiv_invariant p.1.P (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hle := h.quadratic_form_expansion_commutator_idempotent_and_matrix_bounds p.1.P {p} (fun q hq => by rw [Finset.mem_singleton.1 hq])
    (tomain_hypotheses_bundle_automorphic_transfer_framework_2 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.sum_submodule S')
  rw [Finset.sum_singleton, hA] at hle
  rw [basis_equiv_sup_via_to]
  exact ne_top_of_le_ne_top (matroid_structure_entropy_decomposition_determinant_3.bilinear_pairing_finite p.1.P hfin) hle

end basis_change_and_sup_decomposition
end additive_combinatorics_sieve.Field
