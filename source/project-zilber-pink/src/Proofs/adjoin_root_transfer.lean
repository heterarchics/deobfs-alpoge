import Proofs.basis_matrix_ring_hom

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

section section_ctx_13
variable {n ι κ : Type} [Fintype n] [DecidableEq n]

private theorem basis_map_commutes_with_reindex {𝔽 : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (f : κ → ι) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (ite_choice 𝔽 f) = ite_choice ℚ (Prod.map f (id : n → n)) := by
  ext k i
  by_cases h1 : i.1 = f k.1 <;> by_cases h2 : k.2 = i.2 <;>
    simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, ite_choice, Matrix.one_apply, Prod.ext_iff, h1, h2, eq_comm]

end section_ctx_13

namespace tensor_extension_data
variable {T T' : ring_like_structure_on_relation} {n : Type} [Fintype n] [DecidableEq n] (h : tensor_extension_data T T' n) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sub_iff_under_equiv (S : T'.Sub ι) : T'.is_admissible_sub S ↔ T.is_admissible_sub (h.e ι S) := by
  unfold ring_like_structure_on_relation.is_admissible_sub
  rw [← h.mem, ← h.o ι, (h.e ι).le_iff_le]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun t => imp_congr_right fun _ => ?_))
  rw [← h.nat_poly_bound_growth_bound_predicates, ← h.nat_poly_bound_growth_bound_predicates, ← (h.e ι).map_inf, (h.e ι).injective.eq_iff]

theorem cardinality_scaling_under_equiv (S : T'.Sub ι) : T.rank_in_subset (h.e ι S) = Fintype.card n * T'.rank_in_subset S := by
  unfold ring_like_structure_on_relation.rank_in_subset
  rw [← h.o ι, ← h.nat_poly_bound_growth_bound_predicates, ← h.rel, ENNReal.toReal_mul, ENNReal.toReal_natCast]

include h in
theorem val_is_valuation {ℓ : ℕ} (hT : T.scalar_map_padic_val_property ℓ) : T'.scalar_map_padic_val_property ℓ := by
  intro ι _ _ S hS q hq
  apply (h.e ι).injective
  rw [h.map, scalar_matrix_block_diagonal, h.nat_poly_bound_growth_bound_predicates]
  exact hT _ ((h.mem S).1 hS) q hq

theorem equiv_sup_decomposition (S : T'.Sub ι) (S' : T'.Sub κ) :
    h.e (ι ⊕ κ) (S.sum_submodule S') = (h.e ι S).preimage_2 (ite_choice ℤ (Prod.map Sum.inl (id : n → n))) ⊓
      (h.e κ S').preimage_2 (ite_choice ℤ (Prod.map Sum.inr (id : n → n))) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, (h.e _).map_inf, h.comap, h.comap, block_matrix_map_f, block_matrix_map_f]

theorem e_unit_equals_pow : h.e Unit T'.o = T.o.pow (Unit × n) := by
  simpa only [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_unit_eq_id] using h.o Unit

end tensor_extension_data

namespace scalar_extension_data
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : finite_strict_complete_distance.{0} ℚ}
  {N : finite_strict_complete_distance.{0} 𝔽} (st : scalar_extension_data b M N) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem equiv_sup_decomposition (S : N.Sub ι) (S' : N.Sub κ) :
    st.e (ι ⊕ κ) (S.sum_submodule S') = (st.e ι S).preimage_2 (ite_choice ℚ (Prod.map Sum.inl (id : n → n))) ⊓
      (st.e κ S').preimage_2 (ite_choice ℚ (Prod.map Sum.inr (id : n → n))) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, map_inf, st.comap, st.comap, basis_map_commutes_with_reindex, basis_map_commutes_with_reindex]

theorem e_map_commute (t : Matrix κ ι ℤ) (S : N.Sub ι) :
    st.e κ (S.map (matrix_map_int_to_ring 𝔽 t)) = (st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 n t)) := by
  rw [st.map, change_ring_block_matrix]

theorem e_vmap_commute (t : Matrix κ ι ℤ) (S : N.Sub κ) :
    st.e ι (S.preimage_2 (matrix_map_int_to_ring 𝔽 t)) = (st.e κ S).preimage_2 (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 n t)) := by
  rw [st.comap, change_ring_block_matrix]

end scalar_extension_data

theorem map_smul_identity_eq_self {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι : Type} [Fintype ι] [DecidableEq ι] {a : K}
    (ha : a ≠ 0) (S : M.Sub ι) : S.map (a • (1 : Matrix ι ι K)) = S := by
  apply Subtype.ext
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_coe, matrix_to_linear_map_smul, group_action_identity_group_action_lie_algebra_3, Submodule.map_smul _ _ _ ha, Submodule.map_id]

end bounded_height_framework.algebraic_number_theory_minkowski
