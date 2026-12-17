module

public import Proofs.subspace_relation_distributivity
import Proofs.submodule_emetric_space

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal entropy_decomposition_determinant.submodule_emetric_space
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub submodule_emetric_space relation_data_indexed_norm_entropy_fiber
variable {C R : Type} [Preorder C] [Preorder R] {r r' : norm_structure_indexed_norm_entropy_fiber C R} {ρ : relation_data_indexed_norm_entropy_fiber r} {ρ' : relation_data_indexed_norm_entropy_fiber r'}
  {ι infinite_place_coefficient_data : Type} [Fintype ι] [Fintype infinite_place_coefficient_data] {b₀ : infinite_place_coefficient_data → R}

private def val_pair_set (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') (b₀ : infinite_place_coefficient_data → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | sub_equiv_mapped_inductive ρ ρ' b₀ p.1 p.2}

private theorem closure_pair_map_submodule_lattice_relation_2 {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α'] [TopologicalSpace β]
    [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ'] {s : Set (α × α')} {t : Set (β × β')}
    {u : Set (γ × γ')} (f : α → β → γ) (f' : α' → β' → γ') (hf : Continuous fun p : α × β => f p.1 p.2)
    (hf' : Continuous fun p : α' × β' => f' p.1 p.2) {a a' b b'} (ha : (a, a') ∈ closure s)
    (hb : (b, b') ∈ closure t) (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun (p : α × α') (q : β × β') => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : strict_complete_distance.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem sub_map_sup_continuous (L : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ) :
    Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι => p.1.map t ⊔ L :=
  continuous_of_rel_lipschitz_two_var fun _ _ _ _ => le_add_right ((M.rel_join_le _ _ _).trans (M.rel_le_of_monotone_val_preserving t _ _))
private theorem continuous_inf_map_submodule_lattice_relation_2 : Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_2.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_2.Sub κ => p.1 ⊓ p.2.reindex_T t :=
  continuous_of_rel_lipschitz_two_var fun _ _ _ _ => (M.rel_inf_inf_le _ _ _ _).trans (add_le_add le_rfl (M.rel_comap_le_ultrafilter_limit_completeness_2 t _ _))
end ops

private theorem pair_in_closure_of_relation {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : relation_structure ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (val_pair_set ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (sub_equiv_mapped_inductive.mk (.mk a b q p) m)
  | sup _ _ ih_result_5 sub_equiv_mapped =>
    exact closure_pair_map_submodule_lattice_relation_2 (· ⊔ ·) (· ⊔ ·) submodule_emetric_space.continuous_sup_x submodule_emetric_space.continuous_sup_x
      ih_result_5 sub_equiv_mapped fun _ h _ h' => sub_equiv_mapped_inductive.sup_2 h h'
  | inf _ _ ih_result_5 sub_equiv_mapped =>
    exact closure_pair_map_submodule_lattice_relation_2 (· ⊓ ·) (· ⊓ ·) submodule_emetric_space.continuous_inf_x submodule_emetric_space.continuous_inf_x
      ih_result_5 sub_equiv_mapped fun _ h _ h' => sub_equiv_mapped_inductive.combine_x h h'
  | @map ι κ _ _ t _ _ _ ih =>
    exact closure_pair_map_submodule_lattice_relation_2 (fun A _ : ρ.Sub ι => A.map t ⊔ (ρ.low b₀).pow κ)
      (fun A _ : ρ'.Sub ι => A.map t ⊔ (ρ'.low b₀).pow κ) (sub_map_sup_continuous t ((ρ.low b₀).pow κ))
      (sub_map_sup_continuous t ((ρ'.low b₀).pow κ)) ih ih fun _ h _ _ => sub_equiv_mapped_inductive.map t h
  | @comap ι κ _ _ t _ _ _ _ _ _ ih_result_5 sub_equiv_mapped =>
    exact closure_pair_map_submodule_lattice_relation_2 (fun (A : ρ.Sub ι) (B : ρ.Sub κ) => A ⊓ B.reindex_T t)
      (fun (A : ρ'.Sub ι) (B : ρ'.Sub κ) => A ⊓ B.reindex_T t) (continuous_inf_map_submodule_lattice_relation_2 t) (continuous_inf_map_submodule_lattice_relation_2 t)
      ih_result_5 sub_equiv_mapped fun _ h _ h' => sub_equiv_mapped_inductive.reindex_T t h h'
  | lim _ lim lim' ih =>
    exact isClosed_closure.mem_of_tendsto ((tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 lim).prodMk_nhds (tendsto_iff_edist_tendsto_zero_submodule_emetric_space_2.2 lim')) (.of_forall ih)

theorem rel_scales_by_constant_submodule_lattice_relation {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R) (a : ι → C)
    (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : relation_structure ρ ρ' b₀ ι A A') (hB : relation_structure ρ ρ' b₀ ι B B') : ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have closed : IsClosed {p : (ρ.Sub ι × ρ'.Sub ι) × ρ.Sub ι × ρ'.Sub ι |
      ρ'.M.rel p.1.2 p.2.2 = c * ρ.M.rel p.1.1 p.2.1} :=
    isClosed_eq (continuous_rel.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (continuous_rel.comp (continuous_fst.fst.prodMk continuous_snd.fst)))
  have mem : ((A, A'), (B, B')) ∈ closure (val_pair_set ρ ρ' b₀ ι ×ˢ val_pair_set ρ ρ' b₀ ι) := by
    rw [closure_prod_eq]
    exact ⟨pair_in_closure_of_relation hA, pair_in_closure_of_relation hB⟩
  exact closed.closure_subset_iff.2 (fun _ h => sub_equiv_mapped_inductive.rel_scaled_via_approx hN h.1 h.2) mem

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
