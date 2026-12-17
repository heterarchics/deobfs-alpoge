module

public import Proofs.extremal_norm_evaluation
public import Proofs.ultrafilter_limit_submodules
import Proofs.spectral_sum_isometry
import Proofs.spectral_sum_isometry_embedding

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {a₂ : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data
def negative_inner_sum (x x' z : M.F) : ℝ := -(inner_product_form z x + inner_product_form z x')
structure approximation_structure_probabilistic_independence_bounds (X : full_equivalence_data a) (ε : ℝ) where
  H : finsupp_zmod_p p → M.F
  module_map_eq : ∀ (g : eventually_basis_fixing_subgroup p) j, j ≠ 0 → a.to_module_map (reindex_hom_x p nat_succ_embedding g) (H j) = H (g.1 j)
  H_nnreal_smul : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).truncate_step A) ≤ dist X.compose_with_map (X.compose_with_map.truncate_step A) + ε
  norm : |norm_from_origin (H (e p 0)) - norm_from_origin X.compose_with_map| ≤ ε
  mean : |(H (e p 0)).step_mean| ≤ ε
  eval_with_bound : ∀ i ≤ 2, negative_inner_sum (X.f i) (X.h i) (H (e p 0)) ≤ ε
  h_bound_7 : |inner_product_form (H (e p 0)) (X.f 0) + inner_product_form (H (e p 0)) (X.f 1) - (p + 1) * norm_from_origin (X.f 0) ^ 2| ≤ ε
  half_module : (p ^ 2 + p + 1) * (X.scaled_width_nnreal - p * norm_from_origin (X.f 0) ^ 2) ≤
    norm_at_infty (fun s => H (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace approximation_structure_probabilistic_independence_bounds
variable {X : full_equivalence_data a} {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := swap_limit fun n => Φ.H (e p n)
def interleaved_element_construction : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := inner_product_form Φ.H₀ (X.f 0) - (p + 1) * norm_from_origin (X.f 0) ^ 2 / 2
def bounded_pairwise_condition (G : full_equivalence_data a) (η : ℝ) : Prop := ∀ i ≤ 2, negative_inner_sum (G.f i) (G.h i) Φ.H₀ ≤ η
def nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 (η : ℝ) (Z : M.F) : Prop :=
  X.pairwise_condition_abbreviation 0 Z → ∑ s, inner_product_form (X.F (one_point_to_finsupp s)) Z - η * norm_from_origin Z ≤ inner_product_form Φ.H₀ Z
def tree_node_tree_pullback_submodule (η : ℝ) (Y : full_equivalence_data a) : Prop :=
  X.pairwise_condition_abbreviation 0 (Y.f 0) → Y.scaled_width_nnreal ≤ X.scaled_width_nnreal + 2 * (p + 1) * inner_product_form Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * norm_from_origin (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + norm_from_origin (Y.f 0 ⊞₂ X.h 0)) ^ 2
def filter_structure_shift_lift_convexity (η : ℝ) : Prop :=
  ∀ (N : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app ι A) = finite_strict_complete_distance.log_cubed_bound A) (n n' : N.F), step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n' →
    (∀ x, step_function_structure_entropy_decomposition_determinant.is_orthogonal_all_levels n n' (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) x)) →
    ∑ s, inner_product_form (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) (X.F (one_point_to_finsupp s))) n - η * norm_from_origin n ≤ inner_product_form (finite_strict_complete_distance.cone_maps_to_cone φ (h Unit) Φ.H₀) n
theorem depends_on_union_smul : swap_isometry_property fun n => Φ.H (e p n) := fun i j =>
  ⟨a.to_module_map (reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p i j)), shifted_map_pairing_identities.action_is_isometry_shifted_map_pairing_identities a _, shifted_map_pairing_identities.matrix_toLin_smul_apply a _, fun n => by
    rw [Φ.module_map_eq _ _ (basis_ne_zero_x n), shifted_map_pairing_identities.swap_map_eval_on_embedding]⟩
theorem group_action_fixes_b (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) Φ.b = Φ.b := by
  refine Φ.depends_on_union_smul.canonical_center_isometry_fixed (shifted_map_pairing_identities.action_is_isometry_shifted_map_pairing_identities a _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.module_map_eq _ _ (basis_ne_zero_x n), hn]
theorem group_action_fixes (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) Φ.interleaved_element_construction = Φ.interleaved_element_construction := by
  rw [interleaved_element_construction, shifted_map_pairing_identities.norm_preserving_map_additive, shifted_map_pairing_identities.matrix_toLin_smul_apply, Φ.group_action_fixes_b, shifted_map_pairing_identities.action_h_zero_is_fixed]
variable [IsAlgClosed K] (hM : M.top_val = 1)
open partial_spectral_sum_embedding
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
include hM in
theorem exists_map_indexed (i : group_compatible_matroid_morphism a a₂) : ∃ Φ' : approximation_structure_probabilistic_independence_bounds (X.le_map_bounded_linear_combination_extremality_3 i) ε, ∀ j, Φ'.H j = i.to_module_map (Φ.H j) := by
  refine ⟨{
    H j := i.to_module_map (Φ.H j)
    module_map_eq g j hj := by rw [← i.iso_map_commutes_with_equiv, Φ.module_map_eq g j hj]
    H_nnreal_smul c j hc := by rw [Φ.H_nnreal_smul c j hc]
    tail A := by
      rw [commutes_with_embedding_partial_spectral_sum_embedding_3, dist_to_preserved, dist_to_preserved]
      exact Φ.tail A
    norm := by
      rw [commutes_with_embedding_partial_spectral_sum_embedding_3, norm_preserved_under_embedding, norm_preserved_under_embedding]
      exact Φ.norm
    mean := by
      rw [preserved_under_embedding_partial_spectral_sum_embedding_2]
      exact Φ.mean
    eval_with_bound n hn := by simpa only [negative_inner_sum, map_isometry_F, map_isometry_H, inner_preserved_under_embedding] using Φ.eval_with_bound n hn
    h_bound_7 := by simpa only [map_isometry_F, inner_preserved_under_embedding, norm_preserved_under_embedding] using Φ.h_bound_7
    half_module := ?_ }, fun _ => rfl⟩
  simpa only [preserved_under_embedding_partial_spectral_sum_embedding_5, map_isometry_F, map_isometry_H, norm_preserved_under_embedding, ← smul_preserved_under_embedding, ← add_preserved_under_embedding, norm_hom_invariant] using Φ.half_module
def map (i : group_compatible_matroid_morphism a a₂) : approximation_structure_probabilistic_independence_bounds (X.le_map_bounded_linear_combination_extremality_3 i) ε := (Φ.exists_map_indexed hM i).choose
theorem map_H_component (i : group_compatible_matroid_morphism a a₂) (j) : (Φ.map hM i).H j = i.to_module_map (Φ.H j) := (Φ.exists_map_indexed hM i).choose_spec j
theorem map_b_component (i : group_compatible_matroid_morphism a a₂) : (Φ.map hM i).b = i.to_module_map Φ.b := by
  rw [b, b, Φ.depends_on_union_smul.isometry_commutes_with_limit (isometry_of_embedding i)]
  exact congrArg swap_limit (funext fun n => Φ.map_H_component hM i _)
theorem map_component (i : group_compatible_matroid_morphism a a₂) : (Φ.map hM i).interleaved_element_construction = i.to_module_map Φ.interleaved_element_construction := by
  rw [interleaved_element_construction, interleaved_element_construction, map_b_component, add_preserved_under_embedding, smul_preserved_under_embedding]
  rfl
theorem map_sig_component (i : group_compatible_matroid_morphism a a₂) : (Φ.map hM i).sig = i.to_module_map Φ.sig := by
  rw [sig, sig, H₀, map_H_component, add_preserved_under_embedding, smul_preserved_under_embedding, lattice_action_compatibility]
theorem map_preserves_relation_quadratic_embedding_construction_2 (i : group_compatible_matroid_morphism a a₂) {G η} (h : Φ.bounded_pairwise_condition G η) : (Φ.map hM i).bounded_pairwise_condition (G.le_map_bounded_linear_combination_extremality_3 i) η := fun n hn => by
  simpa only [negative_inner_sum, map_H_component, map_isometry_F, map_isometry_H, inner_preserved_under_embedding] using h n hn
end approximation_structure_probabilistic_independence_bounds
def approximation_structure_probabilistic_independence_bounds.good_function_structure_probabilistic_independence_bounds {X : full_equivalence_data a₂} (Φ : approximation_structure_probabilistic_independence_bounds X 0) (i : group_compatible_matroid_morphism a a₂) : Prop :=
  (∀ Z, Φ.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 0 (i.to_module_map Z)) ∧ ∀ Y : full_equivalence_data a, Φ.tree_node_tree_pullback_submodule 0 (Y.le_map_bounded_linear_combination_extremality_3 i)

end entropy_decomposition_determinant.probabilistic_independence_bounds
