module
public import Proofs.scalar_submodule_action
public import Proofs.matrix_reindex_submodule

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace product_subadditivity

theorem rel_product_subadditive (T : ring_like_structure_on_relation) {ι κ : Type} [Fintype ι] [Fintype κ] (A A' : T.Sub ι) (C C' : T.Sub κ) :
    T.rel (A.sum_submodule C) (A'.sum_submodule C') ≤ T.rel A A' + T.rel C C' := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr]
  refine (rel_inf_right_subadditive _ _ _).trans (add_le_add ?_ ?_)
  · exact (rel_mono_left_field_valuation_galois inf_le_left _).trans (distance_structure_entropy_decomposition_determinant.rel_monotone_under_map _ _ _ _)
  · exact (rel_mono_left_field_valuation_galois inf_le_right _).trans (distance_structure_entropy_decomposition_determinant.rel_monotone_under_map _ _ _ _)

open Classical in
theorem basis_sum_decomposition {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} (p_ne_o : measure_preserving_embedding_structure T ω f) (B : field_structure_field_valuation_galois T ω f)
    (ι κ : Type) [Fintype ι] [Fintype κ] :
    B.u (ι ⊕ κ) = ((B.u ι).sum_submodule (B.u κ)).map (equiv_permutation_matrix (Equiv.sumProdDistrib ι κ D).symm) := by
  rw [← p_ne_o.J_pow_eq_Bu B (ι ⊕ κ), interval_module_maps.pow_sum_decomp, p_ne_o.measure_preserving, p_ne_o.J_pow_eq_Bu, p_ne_o.J_pow_eq_Bu]

end product_subadditivity

namespace jacobian_semimodule_scaling
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} {p_ne_o : measure_preserving_embedding_structure T ω f} {B : field_structure_field_valuation_galois T ω f}

theorem sum_set_closed_under_disjoint_union {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ S ∈ admissible_sublattice p_ne_o B ι, ∀ S' ∈ admissible_sublattice p_ne_o B κ,
    S.sum_submodule S' ∈ admissible_sublattice p_ne_o B (ι ⊕ κ) := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [p_ne_o.measure_preserving]
  · exact T.map_preserves _ _ (T.sum_submodule_mem_2 _ hS.1 _ hS'.1)
  · have h := hS.2.add hS'.2
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
    dsimp only
    rw [product_subadditivity.basis_sum_decomposition p_ne_o B ι κ, ring_like_structure_on_relation.map_commutes_shift_lift_convexity _ _ (T.sum_submodule_mem_2 _ B.u_is_closed _ B.u_is_closed),
      ring_like_structure_on_relation.translate_preserves_operation _ B.u_is_closed B.u_is_closed]
    exact (distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _).trans (product_subadditivity.rel_product_subadditive T _ _ _ _)

theorem product_set_closed_under_disjoint_union {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ A ∈ finite_rel_sublattice p_ne_o B ι, ∀ A' ∈ finite_rel_sublattice p_ne_o B κ,
    A.sum_submodule A' ∈ finite_rel_sublattice p_ne_o B (ι ⊕ κ) := by
  intro A hA A' hA'
  refine ⟨sum_set_closed_under_disjoint_union A hA.1 A' hA'.1, ?_⟩
  rw [p_ne_o.measure_preserving, product_subadditivity.basis_sum_decomposition p_ne_o B ι κ]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩)
    ((distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _).trans (product_subadditivity.rel_product_subadditive T _ _ _ _))

end jacobian_semimodule_scaling

end additive_combinatorics_sieve.Field
