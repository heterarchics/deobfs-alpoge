module

public import Proofs.height_function_structure
import Proofs.rat_integral_functional
import Proofs.field_ext_property_implies

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {c : ext_group_action_structure h.toExt}

namespace stabilizer_scalar_invariance_2

theorem support_of_sum {I : Finset pair_index_type_entropy_decomposition_determinant} {y z : h.W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hz : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e e' ⊢
  rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, e, e']

theorem diophantine_approx_scaling (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {y : h.W.M.F} {δ R : ℝ} (hy : step_function_is_staircase y δ R) : step_function_is_staircase (g • y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h1 a]
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h2, map_top]
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h3 a ha, map_bot]

theorem smul_trunc_preserves_validity (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {y : h.W.M.F} (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (g • y) := by
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]
  exact Ext.admissible_under_W_action h.toExt g hy

end stabilizer_scalar_invariance_2

theorem subadditivity_bound_with_log {S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p} (ν : finite_support_family S) {supported_by_K_only : ℝ} (hB : h.joint_deficiency_lower_bound supported_by_K_only) {y z : h.W.M.F}
    {δ R : ℝ} (hδ : 0 < δ) (h_iterated_derivations : δ ≤ R) (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) (is_step_fn : step_function_is_staircase y δ R)
    (house_bound_z : step_function_is_staircase z δ R) : ν.height_correction (y ⊞₂ z) ≤ ν.height_correction y + ν.height_correction z + supported_by_K_only * R * Real.log (2 * R / δ) := by
  obtain ⟨I, hI⟩ := Ext.finite_step_range_condition.field_ext_property_implies hy
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Ext.finite_step_range_condition.field_ext_property_implies hz
  obtain ⟨g, hg⟩ := c.spec (I ∪ J)
  have hyI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) y := hI.mono Finset.subset_union_left
  have hzI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) z := left_kernel_of_one_minus_eps.mono Finset.subset_union_right
  choose n quadratic_form_real_part_nonnegativity hnb using fun p => (S p).link (ν.n p) (ν.lub_value p)
  let τ : h.geometric_data := ⟨ν.supp, n, quadratic_form_real_part_nonnegativity⟩
  have key : ∀ w : h.W.M.F, h.finite_step_range_condition w → renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 (I ∪ J) w → h.corrected_integral_def τ (g • w) = ν.height_correction w := by
    intro w hw hwI
    have hh : h.rat_integral_def (g • w) = h.rat_integral_def w := by
      rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def]; exact Ext.functional_invariant_under_W h.toExt g hw
    have hφ : c.φ w = g • w := hg w hwI
    unfold additive_combinatorics_sieve.Field.masking_structure.corrected_integral_def finite_support_family.height_correction
    rw [hh]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    show h.normalized_log_norm_field_ext_galois_submodule p * (h.pair_equiv_fin_mul p).b (g • w) (n p) = _
    rw [← hφ]
    exact congrArg (h.normalized_log_norm_field_ext_galois_submodule p * ·) (hnb p w)
  have hB' := hB (g • y) (g • z) δ R hδ h_iterated_derivations (stabilizer_scalar_invariance_2.smul_trunc_preserves_validity g hy) (stabilizer_scalar_invariance_2.smul_trunc_preserves_validity g hz)
    (stabilizer_scalar_invariance_2.diophantine_approx_scaling g is_step_fn) (stabilizer_scalar_invariance_2.diophantine_approx_scaling g house_bound_z) τ ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at hB'
  have height_product_bound_height_invariance_and_dependence : g • y ⊞₂ g • z = g • (y ⊞₂ z) := by
    simp only [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action]
  rw [height_product_bound_height_invariance_and_dependence, key _ (Ext.subadditivity_of_evaluation h.toExt hy hz) (stabilizer_scalar_invariance_2.support_of_sum hyI hzI), key y hy hyI,
    key z hz hzI] at hB'
  exact hB'

end spectral_character_approximation.dense_embedding_data
