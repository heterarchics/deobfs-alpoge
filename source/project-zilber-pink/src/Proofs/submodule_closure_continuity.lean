module

public import Proofs.subspace_relation_distributivity
import Proofs.subobject_emetric_space

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal entropy_decomposition_determinant.submodule_emetric_space
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub submodule_emetric_space relation_data_indexed_norm_entropy_fiber
variable {C R : Type} [Preorder C] [Preorder R] {r r' : matrix_norm_structure_indexed_norm_entropy_fiber C R} {ρ : relation_data_indexed_norm_entropy_fiber r}
  {ρ' : relation_data_indexed_norm_entropy_fiber r'} {ι infinite_place_coefficient_data : Type} [Fintype ι] [Fintype infinite_place_coefficient_data] {b₀ : infinite_place_coefficient_data → R}

private def val_pair_set (ρ : relation_data_indexed_norm_entropy_fiber r) (ρ' : relation_data_indexed_norm_entropy_fiber r') (b₀ : infinite_place_coefficient_data → R) (ι : Type) [Fintype ι] :
    Set (ρ.Sub ι × ρ'.Sub ι) := {p | sub_equiv_mapped_inductive ρ ρ' b₀ p.1 p.2}

private theorem closure_pair_map_submodule_lattice_relation_3 {α α' β β' γ γ' : Type} [TopologicalSpace α] [TopologicalSpace α']
    [TopologicalSpace β] [TopologicalSpace β'] [TopologicalSpace γ] [TopologicalSpace γ']
    {s : Set (α × α')} {t : Set (β × β')} {u : Set (γ × γ')} {a a' b b'}
    (ha : (a, a') ∈ closure s) (hb : (b, b') ∈ closure t) (f : α → β → γ) (f' : α' → β' → γ')
    (hf : Continuous fun p : α × β => f p.1 p.2) (hf' : Continuous fun p : α' × β' => f' p.1 p.2)
    (h : ∀ p ∈ s, ∀ q ∈ t, (f p.1 q.1, f' p.2 q.2) ∈ u) : (f a b, f' a' b') ∈ closure u :=
  map_mem_closure₂ (f := fun p q => (f p.1 q.1, f' p.2 q.2))
    ((hf.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (hf'.comp (continuous_fst.snd.prodMk continuous_snd.snd))) ha hb h

section ops
variable {M : strict_complete_distance.{0} ℚ} {κ : Type} [Fintype κ] (t : Matrix κ ι ℚ)
private theorem continuous_map_sup (L : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι => p.1.map t ⊔ L :=
  binary_lipschitz_continuous_submodule_emetric_space (f := fun A (_ : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) => A.map t ⊔ L) fun A A' _ _ =>
    ((M.rel_join_contract _ _ L).trans (M.rel_monotone_map_le t A A')).trans le_self_add
private theorem continuous_inf_map_submodule_lattice_relation_3 :
    Continuous fun p : M.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι × M.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ => p.1 ⊓ p.2.preimage_2 t :=
  binary_lipschitz_continuous_submodule_emetric_space (f := fun A B => A ⊓ B.preimage_2 t) fun A A' B B' =>
    (M.rel_inf_add_le _ _ _ _).trans (add_le_add le_rfl (M.rel_monotone_under_map t B B'))
end ops

private theorem mem_closure_of_lub_condition {A : ρ.Sub ι} {A' : ρ'.Sub ι} (h : relation_structure ρ ρ' b₀ ι A A') :
    (A, A') ∈ closure (val_pair_set ρ ρ' b₀ ι) := by
  induction h with
  | basic a b q p m => exact subset_closure (sub_equiv_mapped_inductive.mk (sub_equiv_inductive.mk a b q p) m)
  | sup _ _ ih_result_4 sub_equiv_mapped_2 =>
    exact closure_pair_map_submodule_lattice_relation_3 ih_result_4 sub_equiv_mapped_2 (· ⊔ ·) (· ⊔ ·) submodule_emetric_space.sup_continuous submodule_emetric_space.sup_continuous
      fun p hp q hq => sub_equiv_mapped_inductive.height_sup_le_bounded_arithmetic_instances_3 hp hq
  | inf _ _ ih_result_4 sub_equiv_mapped_2 =>
    exact closure_pair_map_submodule_lattice_relation_3 ih_result_4 sub_equiv_mapped_2 (· ⊓ ·) (· ⊓ ·) submodule_emetric_space.inf_continuous submodule_emetric_space.inf_continuous
      fun p hp q hq => sub_equiv_mapped_inductive.good_map_inter hp hq
  | @map _ κ _ _ t _ _ _ ih =>
    exact closure_pair_map_submodule_lattice_relation_3 ih ih (fun X _ => X.map t ⊔ (ρ.low b₀).pow κ)
      (fun X _ => X.map t ⊔ (ρ'.low b₀).pow κ) (continuous_map_sup t _) (continuous_map_sup t _)
      fun p hp _ _ => sub_equiv_mapped_inductive.map (A := p.1) (A' := p.2) t hp
  | comap t _ _ ih_result_4 sub_equiv_mapped_2 =>
    exact closure_pair_map_submodule_lattice_relation_3 ih_result_4 sub_equiv_mapped_2 (fun X Y => X ⊓ Y.preimage_2 t) (fun X Y => X ⊓ Y.preimage_2 t)
      (continuous_inf_map_submodule_lattice_relation_3 t) (continuous_inf_map_submodule_lattice_relation_3 t)
      fun p hp q hq => sub_equiv_mapped_inductive.preimage_2 (A := p.1) (A' := p.2) (B := q.1) (B' := q.2) t hp hq
  | lim _ h₁ h₂ ih =>
    exact isClosed_closure.mem_of_tendsto
      ((submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.2 h₁).prodMk_nhds (submodule_emetric_space.tendsto_iff_edist_tendsto_zero_submodule_emetric_space_3.2 h₂)) (Eventually.of_forall ih)

theorem relation_scaling {c : ℝ≥0} (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → R)
    (a : ι → C) (m : Matrix κ ι ℚ), r'.N b a m = c * r.N b a m) {A B : ρ.Sub ι} {A' B' : ρ'.Sub ι}
    (hA : relation_structure ρ ρ' b₀ ι A A') (hB : relation_structure ρ ρ' b₀ ι B B') :
    ρ'.M.rel A' B' = c * ρ.M.rel A B := by
  have key : closure (val_pair_set ρ ρ' b₀ ι ×ˢ val_pair_set ρ ρ' b₀ ι) ⊆
      {x | ρ'.M.rel x.1.2 x.2.2 = c * ρ.M.rel x.1.1 x.2.1} :=
    closure_minimal (fun x hx => sub_equiv_mapped_inductive.rel_scaled_via_approx hN hx.1 hx.2) (isClosed_eq
      (rel_continuous_submodule_emetric_space.comp (continuous_fst.snd.prodMk continuous_snd.snd))
      ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp
        (rel_continuous_submodule_emetric_space.comp (continuous_fst.fst.prodMk continuous_snd.fst))))
  exact key (closure_prod_eq.symm.subset (Set.mk_mem_prod (mem_closure_of_lub_condition hA) (mem_closure_of_lub_condition hB)))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.submodule_lattice_relation
