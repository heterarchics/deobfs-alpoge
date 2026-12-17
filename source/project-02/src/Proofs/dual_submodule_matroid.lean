module

public import Proofs.tree_submodule_pullback
public import Proofs.matroid_submodule_quotient

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.tree_pullback_submodule
open matroid_structure_entropy_decomposition_determinant_2 Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_2.{u} R} {c : M.sub_module_monotone_structure} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_extension_with_pullback {n : ℕ} (x : Fin n → tree_node_tree_pullback_submodule M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : tree_data_tree_pullback_submodule M) (y : ι → tree_node_tree_pullback_submodule M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.leaf_2 ∧ g.submodule_2 = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (if_then_pick R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : tree_data_tree_pullback_submodule M := ⟨n, Fintype.card ι, T.reindex_T (if_then_pick R (Sum.map id e)), x⟩
  refine ⟨g, g.leaf_2 ∘ e, rfl, g.injective_2.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [tree_data_tree_pullback_submodule.submodule_2, ← pull_comp_eq_pull_comap, Sum.elim_comp_map]
    rfl
  · have h := comap_map_id_of_injective (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (if_then_pick R Sum.inl)) h, Sub.map_map_composition_hahn_series_coefficients_and_embeddings, reindex_mul_reindex]
    rfl

def dual_submodule_construction (c : M.sub_module_monotone_structure) {α : Type} (S : M.Sub α) : Submodule R (α → tree_node_tree_pullback_submodule M →₀ R) where
  carrier := {v | adjoin_simple_condition c (sub_2 v S)}
  zero_mem' := top_is_representable.mono fun ω _ => mem_sub_eval.2 (by rw [map_zero_index_is_bot]; exact zero_mem _)
  add_mem' h h' := (adjoin_simple_condition.combine_2 h h').mono fun ω hω => mem_sub_eval.2 (by rw [ev_add_tree_pullback_submodule]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := adjoin_simple_condition.mono h fun ω hω => mem_sub_eval.2 (by rw [evaluation_ratio_scalar]; exact S.1.smul_mem r hω)

theorem dual_submodule_membership {α : Type} {S : M.Sub α} {v : α → tree_node_tree_pullback_submodule M →₀ R} : v ∈ dual_submodule_construction c S ↔ adjoin_simple_condition c (sub_2 v S) := Iff.rfl

theorem dual_submodule_preserves_inf (A B : M.Sub ι) : dual_submodule_construction c (A ⊓ B) = dual_submodule_construction c A ⊓ dual_submodule_construction c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨adjoin_simple_condition.mono h fun _ hω => hω.1, adjoin_simple_condition.mono h fun _ hω => hω.2⟩, fun h => adjoin_simple_condition.combine_2 h.1 h.2⟩

theorem dual_submodule_comap_matrix (t : Matrix κ ι R) (B : M.Sub κ) :
    dual_submodule_construction c (B.reindex_T t) = (dual_submodule_construction c B).comap (base_tag_true (tree_node_tree_pullback_submodule M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, dual_submodule_membership, dual_submodule_membership, sub_eval_matrix_compat]

theorem dual_submodule_map_inequality (t : Matrix κ ι R) (A : M.Sub ι) :
    dual_submodule_construction c (A.map t) ≤ (dual_submodule_construction c A).map (base_tag_true (tree_node_tree_pullback_submodule M →₀ R) t) ⊔ dual_submodule_construction c (⊥ : M.Sub κ) := by
  intro v frame_derivative_formula
  obtain ⟨n, x, V, rfl⟩ := equiv_between_generators v
  let T : M.Sub (Fin n ⊕ ι) := A.reindex_T (if_then_pick R Sum.inr) ⊓ (⊥ : M.Sub κ).reindex_T (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ base_tag_true M.W V (a ∘ Sum.inl) - base_tag_true M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.sub_comap_of_linearMap_mem ?_
    rw [SetLike.mem_coe, Sub.mem_sub_comap, matrix_toLin_fromCols, matrix_toLin_neg_apply, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, group_convolution_form, hpre⟩ := exists_extension_with_pullback x T
  have hg : adjoin_simple_condition c g.pre := adjoin_simple_condition.mono frame_derivative_formula fun ω hω => by
    rw [mem_sub_eval, ev_matrix_commute, ev_single_family] at hω
    obtain ⟨b, hb, e⟩ := Sub.mem_sub_map.1 hω
    rw [hpre, mem_pull_iff]
    exact Sub.sub_map_of_linearMap_mem.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := group_convolution_form ▸ hg.submodule_2
  refine Submodule.mem_sup.2 ⟨_, ⟨lift_ambient_reindex R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [sub_eval_basis_eq_pull]
    exact ((hT _).1 hω).1
  · rw [mem_sub_eval, val_X_subtractive, ev_matrix_commute, ev_matrix_commute, ev_single_family, ev_single_family]
    exact ((hT _).1 hω).2

def dual_submodule_as_structured_instance (c : M.sub_module_monotone_structure) : matroid_submodule_structure M (tree_node_tree_pullback_submodule M →₀ R) where
  ψ := dual_submodule_construction c
  preserves_meet := dual_submodule_preserves_inf
  reindex_comap_psi := dual_submodule_comap_matrix
  tree_pullback_matroid := dual_submodule_map_inequality

theorem dual_submodule_order_iff_le {A B : M.Sub ι} : dual_submodule_construction c A ≤ dual_submodule_construction c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v frame_derivative_formula => adjoin_simple_condition.representable_upward_closed frame_derivative_formula (sub_eval_monotone v h)⟩
  obtain ⟨g, y, hn, hy, hyg, group_convolution_form, hpre⟩ := exists_extension_with_pullback (M := M) Fin.elim0 (A.reindex_T (if_then_pick R Sum.inr))
  have h_submodule_eq_pull : g.submodule_2 = pull y A := by rw [group_convolution_form, ← pull_comp_eq_pull_comap, Sum.elim_comp_inr]
  have hg : adjoin_simple_condition c g.pre := top_is_representable.mono fun ω _ => by
    rw [hpre, mem_pull_iff, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : lift_ambient_reindex R y ∈ dual_submodule_construction c A := by rw [dual_submodule_membership, sub_eval_basis_eq_pull, ← h_submodule_eq_pull]; exact hg.submodule_2
  have hB : adjoin_simple_condition c (pull y B) := sub_eval_basis_eq_pull y B ▸ dual_submodule_membership.1 (h hA)
  exact (h_submodule_eq_pull ▸ hB.zero_index_le_bound hn (pull_is_pull_family hyg B)).congr hy

theorem surjective_hom_preserves_le (M : matroid_structure_entropy_decomposition_determinant_2.{u} R) (c : M.sub_module_monotone_structure) : ∃ (N : matroid_structure_entropy_decomposition_determinant_2.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(dual_submodule_as_structured_instance c).make_instance, (dual_submodule_as_structured_instance c).hom, fun _ _ => (dual_submodule_as_structured_instance c).hom_app_surjective_lattice_hom_quotient_2,
    fun _ _ _ _ => (dual_submodule_as_structured_instance c).hom_le_iff_psi_le.trans dual_submodule_order_iff_le⟩

end entropy_decomposition_determinant.tree_pullback_submodule
