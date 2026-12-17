module

public import Proofs.admissible_group_action
import Proofs.lattice_valuation_preservation

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space
variable {K : Type} [Field K]

structure equiv_structure (W : admissible_structure_entropy_decomposition_determinant K) where
  M : finite_strict_complete_distance.{0} K
  φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom W.M.tomatroid_structure_entropy_decomposition_determinant_2
  step_bound_transfer : finite_strict_complete_distance.preserves_length φ
  F : path_x pair_index_type_entropy_decomposition_determinant → M.F
  map_F : ∀ x : path_x pair_index_type_entropy_decomposition_determinant, x.is_admissible_path_admissible_path_inner_product → finite_strict_complete_distance.cone_maps_to_cone φ (step_bound_transfer Unit) (F x) = W.F x
  act : finite_strict_complete_distance.group_action_on_matroid (exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) M
  map_act : ∀ g ι [Fintype ι] (S : M.Sub ι), φ.app ι ((act.hom g).app ι S) = (W.act.hom g).app ι (φ.app ι S)

namespace equiv_structure
variable {W : admissible_structure_entropy_decomposition_determinant K} (b : equiv_structure W)
theorem phi_commutes_with_step {x : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) (a : ℝ) : b.φ.app Unit ((b.F x).step a) = (W.F x).step a := by
  rw [← b.map_F x h, finite_strict_complete_distance.isometry_step_commutes]
theorem phi_component_injective : Function.Injective (finite_strict_complete_distance.cone_maps_to_cone b.φ (b.step_bound_transfer Unit)) := (finite_strict_complete_distance.isometry_is_isometry _ _).injective
theorem top_val : b.M.top_val = 1 := b.step_bound_transfer.top_val.symm.trans W.mass
theorem action_step_commute (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) (a : ℝ) (h : x.is_admissible_path_admissible_path_inner_product) :
    (b.act.hom g).app Unit ((b.F x).step a) = (b.F (x.move g.1)).step a := b.step_bound_transfer.embedding_zero_component_injective <| by
  rw [b.map_act, b.phi_commutes_with_step h, b.phi_commutes_with_step (h.move g.2), W.action_step_commute g x a h]
theorem inf_step_invariant {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) (h' : x'.is_admissible_path_admissible_path_inner_product) (a a' : ℝ) :
    finite_strict_complete_distance.log_cubed_bound (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') =
      finite_strict_complete_distance.log_cubed_bound (M := W.M) ((W.F x).step a ⊓ (W.F x').step a') := by
  rw [← b.step_bound_transfer, b.φ.hom_map_inf_hom_submodule_lattice_action_2, b.phi_commutes_with_step h, b.phi_commutes_with_step h']
theorem chain_property : intersection_formula path_x.is_admissible_path_admissible_path_inner_product b.F := fun I x x' h h' hc p q r hp hq hr a a' =>
  (b.inf_step_invariant h h' a a').trans (W.chain I x x' h h' hc p q r hp hq hr a a')
theorem normal_form (x x' : path_x pair_index_type_entropy_decomposition_determinant) (h : x.is_admissible_path_admissible_path_inner_product) (h' : x'.is_admissible_path_admissible_path_inner_product) : ∃ p q r, ∀ a a',
    finite_strict_complete_distance.log_cubed_bound (M := b.M) ((b.F x).step a ⊓ (b.F x').step a') = bivariate_gaussian_probability p q r a a' := by
  simpa only [b.inf_step_invariant h h'] using W.normal x x' h h'
theorem loc_scale (ξ : ℝ≥0) (x : path_x pair_index_type_entropy_decomposition_determinant) (hξ : ξ ≠ 0) (h : x.is_admissible_path_admissible_path_inner_product) : b.F (x.loc_scale ξ) = ξ • b.F x :=
  b.phi_component_injective <| by
    have plus : (x.loc_scale ξ).is_admissible_path_admissible_path_inner_product := h.imp fun _ hI => hI.loc_scale (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ))
    rw [finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation, b.map_F _ plus, b.map_F _ h, W.scale ξ x hξ h]
theorem add (I I' : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (h : x.is_valid_path I) (h' : x'.is_valid_path I') (hd : Disjoint I I') :
    b.F (x.add x') = b.F x ⊞₂ b.F x' := b.phi_component_injective <| by
  rw [finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, b.map_F _ ⟨_, h.add h' hd⟩, b.map_F _ ⟨_, h⟩, b.map_F _ ⟨_, h'⟩, W.add I I' x x' h h' hd]
theorem lift (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x : path_x pair_index_type_entropy_decomposition_determinant) (h : x.is_valid_path I) :
    b.F (x.lift ϱ I) = (ϱ • b.F (path_x.F (setoid_ker_on_subset I))) ⊞₂ b.F x := b.phi_component_injective <| by
  rw [finite_strict_complete_distance.isometry_preserves_addition_matroid_filtration_valuation, finite_strict_complete_distance.isometry_preserves_smul_matroid_filtration_valuation, b.map_F _ ⟨_, h.lift ϱ.coe_nonneg⟩, b.map_F _ ⟨I, path_x.F_preserves_support le_rfl⟩,
    b.map_F _ ⟨_, h⟩, W.lift ϱ I x h]
theorem dist_B_F_squared_integral {x x' : path_x pair_index_type_entropy_decomposition_determinant} (h : x.is_admissible_path_admissible_path_inner_product) (h' : x'.is_admissible_path_admissible_path_inner_product) : dist (b.F x) (b.F x') = dist (W.F x) (W.F x') := by
  rw [← b.map_F x h, ← b.map_F x' h', (finite_strict_complete_distance.isometry_is_isometry _ _).dist_eq]
theorem lift_distance_preserved (ϱ : ℝ≥0) (I : Finset pair_index_type_entropy_decomposition_determinant) (x x' : path_x pair_index_type_entropy_decomposition_determinant) (h : x.is_valid_path I) (h' : x'.is_valid_path I) :
    dist (b.F (x.lift ϱ I)) (b.F (x'.lift ϱ I)) = dist (b.F x) (b.F x') := by
  rw [b.dist_B_F_squared_integral ⟨_, h.lift ϱ.coe_nonneg⟩ ⟨_, h'.lift ϱ.coe_nonneg⟩, b.dist_B_F_squared_integral ⟨_, h⟩ ⟨_, h'⟩,
    W.lift_distance_preserved ϱ I x x' h h']
theorem iSup_rel_toReal {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) {y : κ → path_x pair_index_type_entropy_decomposition_determinant} (h : ∀ i, (y i).is_admissible_path_admissible_path_inner_product) (a : κ → ℝ) :
    finite_strict_complete_distance.log_cubed_bound (M := b.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) ((b.F (y i)).step (a i))) =
      finite_strict_complete_distance.log_cubed_bound (M := W.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) ((W.F (y i)).step (a i))) := by
  rw [← b.step_bound_transfer, b.step_bound_transfer.app_iSup]
  simp only [b.φ.hom_commutes_with_smul_span, b.phi_commutes_with_step (h _)]
theorem curried_module {m : ℕ} (c : decomposition_data_entropy_decomposition_determinant m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → path_x pair_index_type_entropy_decomposition_determinant) (a : κ → ℝ) (h : ∀ i j, (x i j).is_valid_path (c.I j)) :
    finite_strict_complete_distance.log_cubed_bound (M := b.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i) ((b.F (c.pow (x i))).step (a i))) =
      finite_strict_complete_distance.log_cubed_bound (M := b.M) (⨆ i, matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_scaled (fun r => v r i)
        ((b.F (path_x.list_sum_admissible_path_inner_product (List.ofFn (x i)))).step (a i))) := by
  rw [b.iSup_rel_toReal v fun i => (c.pow_and_list_preserve_property (h i)).1, b.iSup_rel_toReal v fun i => (c.pow_and_list_preserve_property (h i)).2, W.power c v x a h]

def phi_lattice_hom_def : admissible_structure_entropy_decomposition_determinant K where
  M := b.M
  mass := b.top_val
  F := b.F
  act := b.act.togroup_action_on_matroid
  log_bound_invariant := b.act.log_cubed_bound
  action_step_commute := b.action_step_commute
  chain := b.chain_property
  normal := b.normal_form
  scale := b.loc_scale
  add := b.add
  lift := b.lift
  lift_distance_preserved := b.lift_distance_preserved
  power := b.curried_module
theorem phi_action_commute (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : b.phi_lattice_hom_def.M.F) :
    finite_strict_complete_distance.cone_maps_to_cone b.φ (b.step_bound_transfer Unit) (g • y) = g • finite_strict_complete_distance.cone_maps_to_cone b.φ (b.step_bound_transfer Unit) y :=
  step_function_structure_entropy_decomposition_determinant.ext (funext fun a => b.map_act g Unit (y.step a))
theorem phi_surjective_on_charts : ∀ U ∈ W.step_family, ∃ V ∈ b.phi_lattice_hom_def.step_family, b.φ.app Unit V = U := by
  rintro _ ⟨x, a, h, rfl⟩
  exact ⟨(b.F x).step a, ⟨x, a, h, rfl⟩, b.phi_commutes_with_step h a⟩
theorem chart_coverage_universal {ι : Type} [Fintype ι] (h : ∀ S : b.M.Sub ι, b.φ.app ι S ∈ W.M.approximable_set_matroid_filtration_valuation W.step_family ι) :
    b.phi_lattice_hom_def.M.approximable_set_matroid_filtration_valuation b.phi_lattice_hom_def.step_family ι = Set.univ := Set.eq_univ_of_forall fun S ε hε => by
  obtain ⟨B, hB, d⟩ := h S ε hε
  obtain ⟨B', hB', rfl⟩ := finite_strict_complete_distance.lift_subobject_along_hom b.φ b.phi_surjective_on_charts hB
  exact ⟨B', hB', (b.step_bound_transfer.join_meet_val_diff S B').symm.trans_lt d⟩
end equiv_structure

theorem exists_chart_structure (W : admissible_structure_entropy_decomposition_determinant K) :
    ∃ b : equiv_structure W, ∀ (ι : Type) [Fintype ι], Set.range (b.φ.app ι) = W.M.approximable_set_matroid_filtration_valuation W.step_family ι := by
  have ring_component_def : ∀ x : path_x pair_index_type_entropy_decomposition_determinant, ∃ y : (W.M.gen W.step_family).F, x.is_admissible_path_admissible_path_inner_product →
      finite_strict_complete_distance.cone_maps_to_cone (W.M.place_hom_to_valuation W.step_family) (finite_strict_complete_distance.identity_hom_is_admissible Unit) y = W.F x := fun x => by
    by_cases h : x.is_admissible_path_admissible_path_inner_product
    · obtain ⟨y, hy⟩ := (finite_strict_complete_distance.range_step_characterization (M := W.M) (𝒰 := W.step_family)).ge
        fun a => finite_strict_complete_distance.admissible_implies_in_generated_family (.gen ⟨x, a, h, rfl⟩)
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose F hF using ring_component_def
  obtain ⟨act, hact⟩ := finite_strict_complete_distance.group_action_on_matroid.gen_from_step_converse (𝒰 := W.step_family) ⟨W.act, W.log_bound_invariant⟩
    fun g _ hU => finite_strict_complete_distance.admissible_implies_in_generated_family (admissible_structure_entropy_decomposition_determinant.sub_module_closure_inductive.base_tag_true (.gen hU) g)
  exact ⟨⟨_, _, finite_strict_complete_distance.identity_hom_is_admissible, F, hF, act, hact⟩, fun _ _ => finite_strict_complete_distance.range_eq_generated_family⟩

end entropy_decomposition_determinant.probabilistic_independence_bounds
