module

public import Proofs.extremal_evaluation_infinity
public import Proofs.ultrafilter_limit_structure
import Proofs.isometry_action_invariance
import Proofs.spectral_embedding_isometry

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : finite_strict_complete_distance.{0} K} {a : group_action_on_matroid (eventually_basis_fixing_subgroup p) M} {a₂ : group_action_on_matroid (eventually_basis_fixing_subgroup p) N}
open full_equivalence_data
def codimension_irreducible_component_dimension_3 (x x' z : M.F) : ℝ := -(fin_sum_inclusion z x + fin_sum_inclusion z x')
structure approximation_structure_probabilistic_independence_bounds (X : full_equivalence_data a) (ε : ℝ) where
  H : finsupp_zmod_p p → M.F
  module_map_eq : ∀ (g : eventually_basis_fixing_subgroup p) j, j ≠ 0 → a.to_module_map (reindex_hom_x p nat_succ_embedding g) (H j) = H (g.1 j)
  h_map_smul : ∀ (c : ZMod p) j, c ≠ 0 → H (c • j) = H j
  tail : ∀ A, dist (H (e p 0)) ((H (e p 0)).is_rat_trunc A) ≤ dist X.compose_with_map (X.compose_with_map.is_rat_trunc A) + ε
  norm : |p_adic_norm_formula (H (e p 0)) - p_adic_norm_formula X.compose_with_map| ≤ ε
  mean : |(H (e p 0)).step_mean| ≤ ε
  phi_from_scaled : ∀ i ≤ 2, codimension_irreducible_component_dimension_3 (X.f i) (X.h i) (H (e p 0)) ≤ ε
  h_bound_13 : |fin_sum_inclusion (H (e p 0)) (X.f 0) + fin_sum_inclusion (H (e p 0)) (X.f 1) - (p + 1) * p_adic_norm_formula (X.f 0) ^ 2| ≤ ε
  lift_additivity_formula : (p ^ 2 + p + 1) * (X.scaled_length - p * p_adic_norm_formula (X.f 0) ^ 2) ≤
    norm_at_infty (fun s => H (one_point_to_finsupp s) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 + ε
namespace approximation_structure_probabilistic_independence_bounds
variable {X : full_equivalence_data a} {ε : ℝ} (Φ : approximation_structure_probabilistic_independence_bounds X ε)
abbrev H₀ : M.F := Φ.H (e p 0)
def b : M.F := swap_limit fun n => Φ.H (e p n)
def reindex_family_via_equiv_structure_transfer_via_reindexing : M.F := Φ.b ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.h 0
def sig : M.F := Φ.H₀ ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V'
def g : ℝ := fin_sum_inclusion Φ.H₀ (X.f 0) - (p + 1) * p_adic_norm_formula (X.f 0) ^ 2 / 2
def bounded_pairwise_condition (G : full_equivalence_data a) (η : ℝ) : Prop := ∀ i ≤ 2, codimension_irreducible_component_dimension_3 (G.f i) (G.h i) Φ.H₀ ≤ η
def transcendence_setup_transcendence_approximation_main (η : ℝ) (Z : M.F) : Prop :=
  X.pairwise_condition_abbreviation 0 Z → ∑ s, fin_sum_inclusion (X.F (one_point_to_finsupp s)) Z - η * p_adic_norm_formula Z ≤ fin_sum_inclusion Φ.H₀ Z
def tree_node_tree_pullback_submodule (η : ℝ) (Y : full_equivalence_data a) : Prop :=
  X.pairwise_condition_abbreviation 0 (Y.f 0) → Y.scaled_length ≤ X.scaled_length + 2 * (p + 1) * fin_sum_inclusion Φ.H₀ (Y.f 0 ⊞₂ X.h 0) +
    2 * ((p + 1) * p_adic_norm_formula (Y.f 0 ⊞₂ X.h 0)) ^ 2 + η * (1 + p_adic_norm_formula (Y.f 0 ⊞₂ X.h 0)) ^ 2
def filter_structure_shift_lift_convexity (η : ℝ) : Prop :=
  ∀ (N : finite_strict_complete_distance.{0} K) (φ : M.tomatroid_structure_entropy_decomposition_determinant_4.Hom N.tomatroid_structure_entropy_decomposition_determinant_4)
    (h : ∀ ι [Fintype ι] (A : M.Sub ι), finite_strict_complete_distance.theta_log_map (M := N) (φ.app ι A) = finite_strict_complete_distance.theta_log_map A) (n n' : N.F),
    step_function_structure_entropy_decomposition_determinant.is_orthogonal_pair n n' →
    (∀ x, step_function_structure_entropy_decomposition_determinant.good_matrix_predicate n n' (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) x)) →
    ∑ s, fin_sum_inclusion (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) (X.F (one_point_to_finsupp s))) n - η * p_adic_norm_formula n ≤
      fin_sum_inclusion (finite_strict_complete_distance.lift_filter_from_submodule φ (h Unit) Φ.H₀) n
theorem H_property : swap_symmetric_sequence fun n => Φ.H (e p n) := fun i j =>
  ⟨a.to_module_map (reindex_hom_x p nat_succ_embedding (swap_as_eventually_basis_fixing_element p i j)), linear_map_is_isometry _ _, map_preserves_smul _ _, fun n =>
    (Φ.module_map_eq _ _ (basis_ne_zero_x n)).trans (congrArg Φ.H (group_element_maps_basis _ _ n))⟩
theorem action_fixes_b (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) Φ.b = Φ.b := by
  refine Φ.H_property.isometry_fixes_chebyshev_center (linear_map_is_isometry _ _) ?_
  filter_upwards [g.2] with n hn
  rw [Φ.module_map_eq _ _ (basis_ne_zero_x n), hn]
theorem action_fixes (g : eventually_basis_fixing_subgroup p) : a.to_module_map (reindex_hom_x p nat_succ_embedding g) Φ.reindex_family_via_equiv_structure_transfer_via_reindexing = Φ.reindex_family_via_equiv_structure_transfer_via_reindexing := by
  have hl : a.to_module_map (reindex_hom_x p nat_succ_embedding g) (X.h 0) = X.h 0 :=
    (X.module_map_eq _ _ (basis_vector_is_finite_support 0)).trans (congrArg X.H (restriction_fixes_outside_vector nat_succ_embedding g (by simp)))
  change finite_strict_complete_distance.lift_filter_from_submodule _ _ (_ ⊞₂ _) = _
  rw [map_preserves_addition_matroid_filtration_valuation, map_preserves_smul]
  exact congrArg₂ (· ⊞₂ ·) (Φ.action_fixes_b g) (congrArg _ hl)

variable [IsAlgClosed K] (hM : M.lift_sum_formula = 1)
open partial_spectral_sum_embedding
include hM in
theorem exists_lifted_phi (i : equivariant_morphism_structure a a₂) :
    ∃ Φ' : approximation_structure_probabilistic_independence_bounds (X.map_isometry_bounded_linear_combination_extremality_2 i) ε, ∀ j, Φ'.H j = i.to_module_map (Φ.H j) := by
  refine ⟨⟨fun j => i.to_module_map (Φ.H j), fun g j hj => by rw [← i.morphism_equivariance, Φ.module_map_eq g j hj],
    fun c j hc => congrArg i.to_module_map (Φ.h_map_smul c j hc), fun A => ?_, ?_, ?_, fun k hk => ?_, ?_, ?_⟩,
    fun _ => rfl⟩
  · rw [commutes_with_embedding_partial_spectral_sum_embedding_4, dist_to_preserved, dist_to_preserved]; exact Φ.tail A
  · rw [commutes_with_embedding_partial_spectral_sum_embedding_4, norm_preserved_under_embedding, norm_preserved_under_embedding]; exact Φ.norm
  · rw [preserved_under_embedding_partial_spectral_sum_embedding_2]; exact Φ.mean
  · simpa only [codimension_irreducible_component_dimension_3, full_equivalence_data.f, full_equivalence_data.h, map_isometry_F, map_isometry_H, inner_preserved_under_embedding] using Φ.phi_from_scaled k hk
  · simpa only [full_equivalence_data.f, map_isometry_F, inner_preserved_under_embedding, norm_preserved_under_embedding] using Φ.h_bound_13
  · simpa only [invariant_under_embedding_partial_spectral_sum_embedding, full_equivalence_data.f, full_equivalence_data.h, map_isometry_F, map_isometry_H, norm_preserved_under_embedding, ← hom_preserves_smul, ← hom_preserves_binary_op,
      norm_morphism_invariant] using Φ.lift_additivity_formula
def map (i : equivariant_morphism_structure a a₂) : approximation_structure_probabilistic_independence_bounds (X.map_isometry_bounded_linear_combination_extremality_2 i) ε := (Φ.exists_lifted_phi hM i).choose
theorem map_H_eq_action (i : equivariant_morphism_structure a a₂) (j) : (Φ.map hM i).H j = i.to_module_map (Φ.H j) :=
  (Φ.exists_lifted_phi hM i).choose_spec j
theorem map_preserves_b (i : equivariant_morphism_structure a a₂) : (Φ.map hM i).b = i.to_module_map Φ.b := by
  simp only [approximation_structure_probabilistic_independence_bounds.b, map_H_eq_action]
  exact (Φ.H_property.limit_commutes_with_isometry (isometry_of_embedding i)).symm
theorem map_preserves_quadratic_embedding_construction (i : equivariant_morphism_structure a a₂) : (Φ.map hM i).reindex_family_via_equiv_structure_transfer_via_reindexing = i.to_module_map Φ.reindex_family_via_equiv_structure_transfer_via_reindexing := by
  rw [approximation_structure_probabilistic_independence_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing, approximation_structure_probabilistic_independence_bounds.reindex_family_via_equiv_structure_transfer_via_reindexing, map_preserves_b, hom_preserves_binary_op, hom_preserves_smul]; rfl
theorem map_preserves_sig (i : equivariant_morphism_structure a a₂) : (Φ.map hM i).sig = i.to_module_map Φ.sig := by
  rw [approximation_structure_probabilistic_independence_bounds.sig, approximation_structure_probabilistic_independence_bounds.sig, approximation_structure_probabilistic_independence_bounds.H₀, approximation_structure_probabilistic_independence_bounds.H₀, map_H_eq_action, V_prime_commutes_with_embedding, hom_preserves_binary_op, hom_preserves_smul]
theorem map_preserves_relation_quadratic_embedding_construction_3 (i : equivariant_morphism_structure a a₂) {G η} (h : Φ.bounded_pairwise_condition G η) :
    (Φ.map hM i).bounded_pairwise_condition (G.map_isometry_bounded_linear_combination_extremality_2 i) η := fun k hk => by
  simpa only [codimension_irreducible_component_dimension_3, approximation_structure_probabilistic_independence_bounds.H₀, map_H_eq_action, full_equivalence_data.f, full_equivalence_data.h, map_isometry_F, map_isometry_H, inner_preserved_under_embedding] using h k hk

end approximation_structure_probabilistic_independence_bounds
def approximation_structure_probabilistic_independence_bounds.good_function_structure_probabilistic_independence_bounds {X : full_equivalence_data a₂} (Φ : approximation_structure_probabilistic_independence_bounds X 0) (i : equivariant_morphism_structure a a₂) : Prop :=
  (∀ Z, Φ.transcendence_setup_transcendence_approximation_main 0 (i.to_module_map Z)) ∧ ∀ Y : full_equivalence_data a, Φ.tree_node_tree_pullback_submodule 0 (Y.map_isometry_bounded_linear_combination_extremality_2 i)

end entropy_decomposition_determinant.probabilistic_independence_bounds
