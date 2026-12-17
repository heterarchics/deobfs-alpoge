module

public import Proofs.product_module_homomorphism
import Proofs.midpoint_distance_identities
import Proofs.ultrafilter_limit_congruence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
universe u

namespace finite_strict_complete_distance
variable {R : Type} [CommRing R]
open normed_smul_metric_space
theorem ultraproduct_invariant_subspace_preservation (M : finite_strict_complete_distance.{u} R) (V : M.F) {G : Type} [Group G] (a : group_action_on_matroid G M)
    (hV : ∀ g, a.to_module_map g V = V) : ∃ (C : ℕ → M.filtration_x) (𝒰 : Ultrafilter ℕ) (N : finite_strict_complete_distance.{u} R)
      (U : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 (fun i => (C i).full_step_window_sub) N) (V' : N.F) (b : group_action_on_matroid G N),
      (∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t) ∧ (𝒰 : Filter ℕ) ≤ atTop ∧
      isometric_submodule_morphism (U.map_gen_x fun i => (C i).map_gen_x) V V' ∧ (U.map_gen_x fun i => (C i).map_gen_x).equivariant_submodule_morphism a b ∧
      (∀ g, b.to_module_map g V' = V') ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι ((U.map_gen_x fun i => (C i).map_gen_x).to_module_map V)) (sub_module_finite_indexed ι V')
        ((U.map_gen_x fun i => (C i).map_gen_x).full_step_window_sub ι S) := invariant_vector_ultraproduct_existence M V a hV
theorem ultrafilter_limit_structure_matroid_filtration_valuation.isometry_preserves_parallel {M N : finite_strict_complete_distance.{u} R} {I : Type} {𝒰 : Ultrafilter I} {P : I → finite_strict_complete_distance.{u} R}
    (U : ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 P N) (d : ∀ i, submodule_morphism M (P i)) {n n' : M.F}
    (h : ∀ᶠ i in (𝒰 : Filter I), step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((d i).to_module_map n) ((d i).to_module_map n')) :
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair ((U.map_gen_x d).to_module_map n) ((U.map_gen_x d).to_module_map n') := by
  rw [step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair, U.to_submodule_morphism_coe, U.to_submodule_morphism_coe, ← ((U.limit_submodule_lattice_hom Unit).ultrafilter_limit_add (ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded d n) (ultrafilter_limit_structure_matroid_filtration_valuation.product_of_module_elements_is_bounded d n')).2,
    (U.limit_submodule_lattice_hom Unit).ultrafilter_limit_congr_ultraproduct_limit_completeness_2 (y := fun _ => step_function_structure_entropy_decomposition_determinant.const 0) h, ((U.limit_submodule_lattice_hom Unit).ultraprod_const_real 0).2, step_function_structure_entropy_decomposition_determinant.ultrametric_quotient_zero_mk]
theorem exists_embedding_preserving_invariant_subspace (M : finite_strict_complete_distance.{u} R) (V : M.F) {G : Type} [Group G] (a : group_action_on_matroid G M)
    (hV : ∀ g, a.to_module_map g V = V) : ∃ (N : finite_strict_complete_distance.{u} R) (d : submodule_morphism M N) (V' : N.F) (b : group_action_on_matroid G N),
      isometric_submodule_morphism d V V' ∧ d.equivariant_submodule_morphism a b ∧ (∀ g, b.to_module_map g V' = V') ∧
      (∀ n n' : M.F, step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n' → step_function_structure_entropy_decomposition_determinant.is_fixed_by_group_element n n' V → step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair (d.to_module_map n) (d.to_module_map n')) ∧
      ∀ ι [Fintype ι] (S : M.Sub ι), step_function_structure_entropy_decomposition_determinant.is_orthogonal_at_level (sub_module_finite_indexed ι (d.to_module_map V)) (sub_module_finite_indexed ι V') (d.full_step_window_sub ι S) := by
  obtain ⟨C, 𝒰, N, U, V', b, hC, -, h₁, h₂, h₃, h₄⟩ := ultraproduct_invariant_subspace_preservation M V a hV
  refine ⟨N, _, V', b, h₁, h₂, h₃, fun n n' h hk => U.isometry_preserves_parallel _ (.of_forall fun i => ?_), h₄⟩
  refine (C i).chain_equiv_preserved h fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  exacts [h.mirror_set_closure_properties.2.1, h.mirror_set_closure_properties.1, hk t]
def group_action_on_matroid.triv (G : Type) [Group G] (M : finite_strict_complete_distance.{u} R) : group_action_on_matroid G M :=
  ⟨⟨fun _ => matroid_structure_entropy_decomposition_determinant_2.Hom.to_nnreal_instance _, fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, fun _ _ _ _ => rfl⟩
theorem exists_quotient_by_direction (M : finite_strict_complete_distance.{u} R) (V : M.F) :
    ∃ (N : finite_strict_complete_distance.{u} R) (d : submodule_morphism M N) (V' : N.F), isometric_submodule_morphism d V V' :=
  let ⟨N, d, V', _, h, _⟩ := exists_embedding_preserving_invariant_subspace M V (group_action_on_matroid.triv Unit M) fun _ => rfl
  ⟨N, d, V', h⟩
namespace isometric_submodule_morphism
variable {M N : finite_strict_complete_distance.{u} R} {d : submodule_morphism M N} {V : M.F} {V' : N.F} (h : isometric_submodule_morphism d V V')
include h
theorem quotient_map_commutes_with_smul (x : M.F) (t : ℝ≥0) : d.to_module_map (x ⊞₂ t • V) = d.to_module_map x ⊞₂ t • d.to_module_map V := by
  rw [d.smul_preserves_sup, d.group_action_smul_linear]
  rw [d.group_action_smul_linear, bregman_smul_right, bregman_smul_right, h.up_n_eq_low_iff]
theorem quotient_dist_as_infimum (x y : M.F) : dist (d.to_module_map x) (d.to_module_map y) = ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) :=
  tendsto_nhds_unique (h.dist_eq x y) (translation_distance_tendsto_inf V x y)
theorem quotient_dist_eq_when_additive {x y : M.F} (e : inner_product_form V (x ⊞₂ y) = inner_product_form V x + inner_product_form V y) : dist (d.to_module_map x) (d.to_module_map y) = dist x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    translation_isometry (by simp only [bregman_smul_left, e, mul_add])
  simp only [h.quotient_dist_as_infimum, flat, ciInf_const]
end isometric_submodule_morphism
theorem filtration_x.quotient_dist_eq_when_additive {M : finite_strict_complete_distance.{u} R} (C : M.filtration_x) {V x y : M.F}
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = V.step a) (e : inner_product_form V (x ⊞₂ y) = inner_product_form V x + inner_product_form V y) :
    inner_product_form (C.step_chart_map x) (C.step_chart_map y) = inner_product_form x y := by
  have flat : ∀ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y := fun t =>
    translation_isometry (by simp only [bregman_smul_left, e, mul_add])
  have ge := C.inf_dist_le_proj_dist hC x y
  simp only [flat, ciInf_const] at ge
  have eq : dist (C.map_gen_x.to_module_map x) (C.map_gen_x.to_module_map y) = dist x y :=
    le_antisymm (by simpa using C.map_gen_x.projection_is_lipschitz_one.dist_le_mul x y) ge
  rw [← C.to_submodule_morphism_coe, ← C.to_submodule_morphism_coe, inner_product_form, inner_product_form, eq, C.map_gen_x.norm_preserved_under_partial_spectral_sum, C.map_gen_x.norm_preserved_under_partial_spectral_sum]
theorem dist_invariant_under_V_translation {M : finite_strict_complete_distance.{u} R} {V x y : M.F} (e : inner_product_form V (x ⊞₂ y) = inner_product_form V x + inner_product_form V y) (t : ℝ≥0) :
    dist (x ⊞₂ t • V) (y ⊞₂ t • V) = dist x y :=
  translation_isometry (by simp only [bregman_smul_left, e, mul_add])
end finite_strict_complete_distance

end entropy_decomposition_determinant
