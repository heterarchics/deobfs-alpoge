module

public import Proofs.ultrapower_hom_lift
import Proofs.midpoint_distance_identities
import Proofs.cauchy_limit_equiv

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
open normed_smul_metric_space

theorem dist_invariant_under_translation_matroid_filtration_valuation {M : finite_strict_complete_distance.{u} R} {V x y : M.F} (e : inner_product_form V (x ⊞₂ y) = inner_product_form V x + inner_product_form V y)
    (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := by
  exact dist_invariant_under_additive_map (by simp only [inner_smul_left_nnreal, e, mul_add])

private theorem ultraproduct_preserves_approximation {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)]
    {N : Type u} [valued_complete_lattice N] (U : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N) {x x' : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)} (hx : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x)
    (hx' : step_function_structure_entropy_decomposition_determinant.ultrafilter_approximable 𝒰 x') (h : ∀ᶠ i in (𝒰 : Filter I), step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (x' i)) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (U.ultralimit x) (U.ultralimit x') := by
  classical
  let y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i) := fun i => if step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (x' i) then x i else 0
  let y' : ∀ i, step_function_structure_entropy_decomposition_determinant (L i) := fun i => if step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (x i) (x' i) then x' i else 0
  have t : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y, hi])
  have t' : Tendsto (fun i => dist (x' i) (y' i)) 𝒰 (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [y', hi])
  rw [U.limit_eq_under_tendsto_zero hx t, U.limit_eq_under_tendsto_zero hx' t']
  refine U.ultrapower_respects_relation (hx.cauchy_of_tendsto_zero_dist t) fun i => ?_
  dsimp only [y, y']
  split_ifs with hi
  exacts [hi, normed_smul_metric_space.op_zero_right 0]

theorem group_action_approximation_existence (M : finite_strict_complete_distance.{u} R) (V : M.F) {G : Type} [Group G] (a : group_action_on_matroid G M)
    (hV : ∀ g, a.to_module_map g V = V) : ∃ (C : ℕ → M.filtration_x) (𝒰 : Ultrafilter ℕ) (N : finite_strict_complete_distance.{u} R)
      (U : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 (fun i => (C i).to_onnf_abbrev) N) (V' : N.F) (b : group_action_on_matroid G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      asymptotic_cone_structure (U.map_gen_x fun i => (C i).map_gen_x) V V' ∧ (U.map_gen_x fun i => (C i).map_gen_x).cone_group_action_compat a b ∧
      (∀ g, b.to_module_map g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι),
        step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V)) (rank_of_pow_sub_def ι V')
        ((U.map_gen_x fun i => (C i).map_gen_x).to_onnf_abbrev ι S) :=
  fixed_point_implies_ultraproduct_construction M V a hV

theorem ultraproduct_module_structure_matroid_filtration_valuation.isometry_preserves_eq_dist {M N : finite_strict_complete_distance.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{u} R}
    (U : ultraproduct_module_structure_matroid_filtration_valuation 𝒰 P N) (d : ∀ i, chain_transfer_class M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d i).to_module_map n) ((d i).to_module_map n')) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((U.map_gen_x d).to_module_map n) ((U.map_gen_x d).to_module_map n') := by
  rw [U.cone_map_eq_cofinite_map, U.cone_map_eq_cofinite_map]
  exact ultraproduct_preserves_approximation (U.ultraproduct_submodule_lattice_hom Unit) (ultraproduct_module_structure_matroid_filtration_valuation.ultrafilter_limit_of_morphism_images (𝒰 := 𝒰) d n)
    (ultraproduct_module_structure_matroid_filtration_valuation.ultrafilter_limit_of_morphism_images (𝒰 := 𝒰) d n') h

theorem group_action_embedding_existence (M : finite_strict_complete_distance.{u} R) (V : M.F) {G : Type} [Group G] (a : group_action_on_matroid G M)
    (hV : ∀ g, a.to_module_map g V = V) : ∃ (N : finite_strict_complete_distance.{u} R) (d : chain_transfer_class M N) (V' : N.F) (b : group_action_on_matroid G N),
      asymptotic_cone_structure d V V' ∧ d.cone_group_action_compat a b ∧ (∀ g, b.to_module_map g V' = V') ∧
      (∀ n n' : M.F, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n' → step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' V → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map n) (d.to_module_map n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (rank_of_pow_sub_def ι (d.to_module_map V)) (rank_of_pow_sub_def ι V') (d.to_onnf_abbrev ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, hg, he, hb, hk⟩ := group_action_approximation_existence M V a hV
  refine ⟨N, U.map_gen_x fun i => (C i).map_gen_x, V', b, hg, he, hb, fun n n' hn hn' => ?_, hk⟩
  refine U.isometry_preserves_eq_dist _ (Filter.Eventually.of_forall fun i => ?_)
  rw [filtration_x.cone_map_eq_cofinite_map, filtration_x.cone_map_eq_cofinite_map]
  refine (C i).approximation_preserved_under_map_chain_submodule_lifts hn fun j => ?_
  rcases hC i j with h | h | ⟨t, h⟩ <;> rw [h]
  exacts [hn.sublattice_structure.2.1, hn.sublattice_structure.1, hn' t]

def group_action_on_matroid.triv (G : Type) [Group G] (M : finite_strict_complete_distance.{u} R) : group_action_on_matroid G M :=
  ⟨⟨fun _ => matroid_structure_entropy_decomposition_determinant_4.Hom.pred_dom_toNNReal _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩

theorem approximation_embedding_existence (M : finite_strict_complete_distance.{u} R) (V : M.F) :
    ∃ (N : finite_strict_complete_distance.{u} R) (d : chain_transfer_class M N) (V' : N.F), asymptotic_cone_structure d V V' := by
  obtain ⟨N, d, V', -, h, -⟩ := group_action_embedding_existence M V (group_action_on_matroid.triv Unit M) fun _ => rfl
  exact ⟨N, d, V', h⟩

namespace asymptotic_cone_structure
variable {M N : finite_strict_complete_distance.{u} R} {d : chain_transfer_class M N} {V : M.F} {V' : N.F} (h : asymptotic_cone_structure d V V')
include h

theorem distribution_additive_scaling (x : M.F) (t : ℝ≥0) : d.to_module_map (x ⊞₂ t • V) = d.to_module_map x ⊞₂ t • d.to_module_map V := by
  have hs : inner_product_form (d.to_module_map x) (d.to_module_map (t • V)) = inner_product_form x (t • V) := by
    rw [d.equivariant_map_smul, inner_smul_right_normed_cone_structure, inner_smul_right_normed_cone_structure, h.invariant_x]
  rw [d.equivariant_map_additive hs, d.equivariant_map_smul]

theorem embedding_distance_formula_quotient_embedding_isometry (x y : M.F) :
    dist (d.to_module_map x) (d.to_module_map y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (tendsto_dist_along_ray_to_infimum V x y)

theorem embedding_isometry_additive {x y : M.F} (e : inner_product_form V (x ⊞₂ y) = inner_product_form V x + inner_product_form V y) :
    dist (d.to_module_map x) (d.to_module_map y) = dist x y := by
  rw [h.embedding_distance_formula_quotient_embedding_isometry]
  simp only [dist_invariant_under_translation_matroid_filtration_valuation e, ciInf_const]
end asymptotic_cone_structure

theorem filtration_x.embedding_isometry_additive {M : finite_strict_complete_distance.{u} R} (C : M.filtration_x) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a)
    (e : inner_product_form V (x ⊞₂ y) = inner_product_form V x + inner_product_form V y) :
    inner_product_form (C.chain_module_map x) (C.chain_module_map y) = inner_product_form x y := by
  have h1 := C.dist_inf_bound_filtration_chain_constructions hC x y
  simp only [dist_invariant_under_translation_matroid_filtration_valuation e, ciInf_const] at h1
  have h2 := C.map_gen_x.determinant_lipschitz_one.dist_le_mul x y
  have n1 := C.map_gen_x.determinant_preserves_norm x
  have composite_ceil := C.map_gen_x.determinant_preserves_norm y
  simp only [filtration_x.cone_map_eq_cofinite_map, NNReal.coe_one, one_mul] at h2 n1 composite_ceil
  simp only [inner_product_form, n1, composite_ceil, le_antisymm h2 h1]
end finite_strict_complete_distance

end entropy_decomposition_determinant
