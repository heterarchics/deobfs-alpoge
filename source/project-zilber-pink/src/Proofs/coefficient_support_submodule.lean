module

public import Proofs.tree_pullback_submodule
public import Proofs.matroid_rank_lattice_quotient

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.tree_pullback_submodule
open matroid_structure_entropy_decomposition_determinant_4 Function Set
universe u

variable {R : Type} [CommRing R] {M : matroid_structure_entropy_decomposition_determinant_4.{u} R} {c : M.SubmoduleRelation} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem existence_of_extension_with_properties_tree_pullback_submodule {n : ℕ} (x : Fin n → tree_node_tree_pullback_submodule M) (T : M.Sub (Fin n ⊕ ι)) :
    ∃ (g : tree_data_tree_pullback_submodule M) (y : ι → tree_node_tree_pullback_submodule M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.leaf_2 ∧ g.four_point_cayley_matrix = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (ite_choice R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : tree_data_tree_pullback_submodule M := ⟨n, _, T.preimage_2 (ite_choice R (Sum.map id e)), x⟩
  refine ⟨g, g.leaf_2 ∘ e, rfl, g.tree_leaf_data_is_injective.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · show pull _ _ = _
    rw [← pull_composition_identity, Sum.elim_comp_map]
    rfl
  · show pull x ((T.preimage_2 (ite_choice R (Sum.map id e))).map (ite_choice R Sum.inl)) = _
    refine congrArg (pull x) (Sub.ext fun w => ?_)
    simp only [Sub.sub_map_pi_index_mem_iff, Sub.sub_comap_of_linearMap_mem]
    refine ⟨fun ⟨z, hz, h⟩ => ⟨_, hz, h⟩, fun ⟨z, hz, h⟩ => ⟨z ∘ Sum.map id e.symm, ?_, h⟩⟩
    simpa [comp_assoc] using hz

def coefficient_support_submodule (c : M.SubmoduleRelation) {α : Type} (S : M.Sub α) : Submodule R (α → tree_node_tree_pullback_submodule M →₀ R) where
  carrier := {v | admissible_tree_pullback_submodule c (sub_2 v S)}
  zero_mem' := admissible_top.mono fun ω _ => by simp [mem_iff_ev_mem, cong_app_zero]
  add_mem' h h' := (h.good_map_inter h').mono fun ω ⟨h1, h2⟩ => by
    rw [mem_iff_ev_mem, ev_add_valuation_approximation_4]
    exact S.1.add_mem h1 h2
  smul_mem' r _ h := h.mono fun ω h1 => by
    rw [mem_iff_ev_mem, homogeneous_eval_scalar_mul]
    exact S.1.smul_mem r h1

theorem mem_coefficient_support_submodule_iff {α : Type} {S : M.Sub α} {v : α → tree_node_tree_pullback_submodule M →₀ R} :
    v ∈ coefficient_support_submodule c S ↔ admissible_tree_pullback_submodule c (sub_2 v S) := Iff.rfl

theorem coefficient_support_submodule_preserves_inf (A B : M.Sub ι) : coefficient_support_submodule c (A ⊓ B) = coefficient_support_submodule c A ⊓ coefficient_support_submodule c B := by
  ext v
  simp only [Submodule.mem_inf, mem_coefficient_support_submodule_iff, sub_2, Sub.submodule_inf_carrier, Submodule.comap_inf]
  exact ⟨fun h => ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h => h.1.good_map_inter h.2⟩

theorem comap_map_submodule_matrix (t : Matrix κ ι R) (B : M.Sub κ) :
    coefficient_support_submodule c (B.preimage_2 t) = (coefficient_support_submodule c B).comap (multiplicative_action_instance (tree_node_tree_pullback_submodule M →₀ R) t) := by
  ext
  simp only [Submodule.mem_comap, mem_coefficient_support_submodule_iff, map_mul_tree_pullback_submodule]

private theorem mem_affine_chart_iff {n : ℕ} (t : Matrix κ ι R) (V : Matrix κ (Fin n) R) (A : M.Sub ι)
    (z : Fin n ⊕ ι → M.W) :
    z ∈ (A.preimage_2 (ite_choice R Sum.inr) ⊓ (⊥ : M.Sub κ).preimage_2 (t * ite_choice R Sum.inr - V * ite_choice R Sum.inl)).1 ↔
      z ∘ Sum.inr ∈ A.1 ∧ multiplicative_action_instance M.W t (z ∘ Sum.inr) = multiplicative_action_instance M.W V (z ∘ Sum.inl) := by
  simp only [Sub.submodule_inf_carrier, Submodule.mem_inf, Sub.mem_preimage_iff_x, Sub.sub_bot_coe, Submodule.mem_bot, matrix_vec_mul_sub,
    reindex_map_apply_eq_comp, sub_eq_zero]
  rw [← reindex_map_apply_eq_comp (R := R) Sum.inr z, ← reindex_map_apply_eq_comp (R := R) Sum.inl z, witt_matrix_action_mul, witt_matrix_action_mul]
  rfl

theorem map_submodule_le_comap_map (t : Matrix κ ι R) (A : M.Sub ι) :
    coefficient_support_submodule c (A.map t) ≤ (coefficient_support_submodule c A).map (multiplicative_action_instance (tree_node_tree_pullback_submodule M →₀ R) t) ⊔ coefficient_support_submodule c (⊥ : M.Sub κ) := by
  intro v boolean_component_weight
  obtain ⟨n, x, V, rfl⟩ := span_equality_invertible_matrix v
  obtain ⟨g, y, -, -, -, group_convolution_form, hpre⟩ := existence_of_extension_with_properties_tree_pullback_submodule x
    (A.preimage_2 (ite_choice R Sum.inr) ⊓ (⊥ : M.Sub κ).preimage_2 (t * ite_choice R Sum.inr - V * ite_choice R Sum.inl))
  have hg : admissible_tree_pullback_submodule c g.four_point_cayley_matrix := admissible_tree_pullback_submodule.four_point_cayley_matrix <| hpre ▸ boolean_component_weight.mono fun ω hω => by
    rw [mem_iff_ev_mem, ev_map_mul_commutes, ev_single_eq_comp, Sub.mem_map_iff_exists] at hω
    obtain ⟨a, ha, hypotheses_imply_all_satisfying⟩ := hω
    exact Sub.sub_map_pi_index_mem_iff.2 ⟨Sum.elim (ω ∘ x) a, (mem_affine_chart_iff t V A _).2 ⟨ha, hypotheses_imply_all_satisfying⟩, rfl⟩
  rw [group_convolution_form] at hg
  refine Submodule.mem_sup.2 ⟨_, ⟨lift_ambient_reindex R y, ?_, rfl⟩, _, ?_, add_sub_cancel _ _⟩
  · rw [SetLike.mem_coe, mem_coefficient_support_submodule_iff, of_basis_eq_pull]
    exact hg.mono fun ω hω => ((mem_affine_chart_iff t V A _).1 hω).1
  · refine hg.mono fun ω hω => ?_
    simpa [mem_iff_ev_mem, aeval_sub_2, ev_map_mul_commutes, ev_single_eq_comp, sub_eq_zero, comp_assoc] using
      ((mem_affine_chart_iff t V A _).1 (pull_mem_iff.1 hω)).2.symm

def dual_submodule_as_structured_instance (c : M.SubmoduleRelation) : matroid_rank_function_structure M (tree_node_tree_pullback_submodule M →₀ R) where
  ψ := coefficient_support_submodule c
  preserves_meet_2 := coefficient_support_submodule_preserves_inf
  reindex_comap_psi := comap_map_submodule_matrix
  tree_pullback_matroid := map_submodule_le_comap_map

theorem invariant_le_iff_submodule_le {A B : M.Sub ι} : coefficient_support_submodule c A ≤ coefficient_support_submodule c B ↔ c.le A B := by
  obtain ⟨g, y, hn, hy, hyg, group_convolution_form, hpre⟩ := existence_of_extension_with_properties_tree_pullback_submodule Fin.elim0 (A.preimage_2 (ite_choice R Sum.inr))
  have hA : pull y A = g.four_point_cayley_matrix := by rw [group_convolution_form, ← pull_composition_identity, Sum.elim_comp_inr]
  have hg : admissible_tree_pullback_submodule c g.four_point_cayley_matrix := admissible_tree_pullback_submodule.four_point_cayley_matrix <| hpre ▸ admissible_top.mono fun ω _ =>
    pull_mem_iff.2 (by convert Submodule.zero_mem _)
  refine ⟨fun h => Le.congr hy ?_, fun h v boolean_component_weight => admissible_tree_pullback_submodule.admissible_le_mono boolean_component_weight (sub_eval_monotone v h)⟩
  rw [hA]
  exact admissible_tree_pullback_submodule.square_swap_symmetry hn (pull_is_pull_family hyg B) (of_basis_eq_pull y B ▸ h (mem_coefficient_support_submodule_iff.2 (by rwa [of_basis_eq_pull, hA])))

theorem exists_surjective_hom_preserving_le (M : matroid_structure_entropy_decomposition_determinant_4.{u} R) (c : M.SubmoduleRelation) : ∃ (N : matroid_structure_entropy_decomposition_determinant_4.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(dual_submodule_as_structured_instance c).main_application_U, (dual_submodule_as_structured_instance c).hom, fun _ _ => (dual_submodule_as_structured_instance c).hom_app_surjective_lattice_hom_quotient_3,
    fun _ _ _ _ => (dual_submodule_as_structured_instance c).hom_app_le_iff_psi_le.trans invariant_le_iff_submodule_le⟩

end entropy_decomposition_determinant.tree_pullback_submodule
