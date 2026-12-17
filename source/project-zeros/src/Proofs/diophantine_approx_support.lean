module

public import Proofs.stabilizer_subadditivity_bound
import Proofs.rat_integral_functional
import Proofs.field_ext_coprime_decomposition
import Proofs.quotient_seminorm_projection
import Proofs.entropy_step_convolution_2
import Proofs.convex_cone_partial_sums
import Proofs.renaming_dependent_functions
import Proofs.normed_cone_structure

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.dense_embedding_data.approximation_log_bound
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace support_family_construction

theorem diophantine_approx_preserved_under_action (h : Ext L) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) {y : h.W.M.F} {δ R : ℝ} (hy : step_function_is_staircase y δ R) :
    step_function_is_staircase (h.W.cyclic_permutation g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, ← h1 a]
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h2]; simp
  · rw [admissible_structure_entropy_decomposition_determinant.step_commutes_with_group_action_admissible_group_action, h3 a ha]; simp

theorem support_of_sum {h : Ext L} {I : Finset pair_index_type_entropy_decomposition_determinant} {y z : h.W.M.F} (hy : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I y) (hz : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I z) :
    renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def] at e e' ⊢
  rw [admissible_structure_entropy_decomposition_determinant.action_preserves_addition_admissible_group_action, e, e']

def mk_support_family {h : masking_structure L} {c : ext_group_action_structure h.toExt} (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L)) : finite_support_family S :=
  ⟨s, fun _ => filtration_data_field_galois_approximation.o, fun p => (S p).pair_equiv_fin_mul.rank_zero_eq_zero⟩

theorem mk_support_family_eval {h : masking_structure L} {c : ext_group_action_structure h.toExt} (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p) (s : Finset (place_type_measure_minkowski_constructions L))
    (y : h.W.M.F) : (mk_support_family S s).height_correction y = lattice_reindexing_linear_maps S s y := by
  simp only [finite_support_family.height_correction, lattice_reindexing_linear_maps, mk_support_family]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : (S p).b y filtration_data_field_galois_approximation.o = 0 := (S p).pair_equiv_fin_mul.b_at_origin_is_zero y
  rw [e, add_zero]

end support_family_construction

theorem exists_approximation_with_log_bound {h : masking_structure L} {supported_by_K_only : ℝ} (hB : h.joint_deficiency_lower_bound supported_by_K_only) {c : ext_group_action_structure h.toExt} (S : ∀ p : place_type_measure_minkowski_constructions L, dense_embedding_data h c p)
    (s : Finset (place_type_measure_minkowski_constructions L)) {w : h.W.M.F} {I : Finset pair_index_type_entropy_decomposition_determinant} {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hw : h.finite_step_range_condition w) (hI : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I w) (hM : step_function_is_staircase w δ r) :
    ∃ (w' : h.W.M.F) (I' : Finset pair_index_type_entropy_decomposition_determinant), h.finite_step_range_condition w' ∧ renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I' w' ∧ step_function_is_staircase w' δ (2 * r) ∧
      lattice_reindexing_linear_maps S s w' ≤ 2 * lattice_reindexing_linear_maps S s w + supported_by_K_only * r * Real.log (2 * r / δ) ∧
      norm_from_origin (proj_onto_set w') ≤ 2 * norm_from_origin (proj_onto_set w) ∧ norm_from_origin w' ^ 2 ≤ 2 * norm_from_origin w ^ 2 + 2 * norm_from_origin (proj_onto_set w) ^ 2 := by
  classical
  obtain ⟨g, I₂, hI₂, hex⟩ := exists_disjoint_extension I I
  have hud : g • w = h.W.cyclic_permutation g w := admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def h.W g w
  have huF : h.finite_step_range_condition (g • w) := hud ▸ h.toExt.admissible_under_W_action g hw
  have h_u_in_m : step_function_is_staircase (g • w) δ r := hud ▸ support_family_construction.diophantine_approx_preserved_under_action h.toExt g hM
  have h_u_2 : renaming_disjoint_stabilizer_probabilistic_independence_bounds_3 I₂ (g • w) := by
    have e := renaming_disjoint_stabilizer_probabilistic_independence_bounds_3.H_property (I := ∅) (by simpa using hI) hex (by simp)
    simpa using e
  have h_d_in_ideal : Disjoint I I₂ := (hI₂.mono_right Finset.subset_union_left).symm
  have hpu : proj_onto_set (g • w) = proj_onto_set w := (h.toExt.quotient_map_is_additive_and_homogeneous w w 0 g).2.2.2
  refine ⟨w ⊞₂ g • w, I ∪ I₂, h.toExt.subadditivity_of_evaluation hw huF, ?_, ?_, ?_, ?_, ?_⟩
  · exact support_family_construction.support_of_sum (hI.mono Finset.subset_union_left) (h_u_2.mono Finset.subset_union_right)
  · rw [two_mul]
    exact step_function_is_staircase.box hδ hM h_u_in_m
  · have height_product_bound_height_invariance_and_dependence := dense_embedding_data.subadditivity_bound_with_log (support_family_construction.mk_support_family S s) hB hδ hδr hw huF hM h_u_in_m
    rw [support_family_construction.mk_support_family_eval, support_family_construction.mk_support_family_eval, support_family_construction.mk_support_family_eval] at height_product_bound_height_invariance_and_dependence
    have hh : h.rat_integral_def (g • w) = h.rat_integral_def w := by rw [hud]; exact h.toExt.functional_invariant_under_W g hw
    have hu : lattice_reindexing_linear_maps S s (g • w) = lattice_reindexing_linear_maps S s w := by
      simp only [lattice_reindexing_linear_maps, hh, (S _).offset_invariant_under_scalar_action]
    linarith
  · rw [(h.toExt.quotient_map_is_additive_and_homogeneous w (g • w) 1 g).2.1, hpu]
    have e := norm_sq_expansion (proj_onto_set w) (proj_onto_set w)
    rw [norm_sq_eq_sq_norm] at e
    nlinarith [norm_nonneg_normed_cone_structure_3 (proj_onto_set w ⊞₂ proj_onto_set w), norm_nonneg_normed_cone_structure_3 (proj_onto_set w)]
  · have H_product_rule := h.toExt.field_ext_cross_interaction I I₂ h_d_in_ideal w w (g • w) (g • w) hI hI h_u_2 h_u_2
    have norm_sq_eq_3 : norm_from_origin (g • w) ^ 2 = norm_from_origin w ^ 2 := by
      rw [← norm_sq_eq_sq_norm, ← norm_sq_eq_sq_norm, hud, admissible_structure_entropy_decomposition_determinant.invariant_under_group_action_admissible_group_action_3]
    have hip : inner_product_form w (g • w) = norm_from_origin (proj_onto_set w) ^ 2 := by rw [H_product_rule.2.1, hpu, norm_sq_eq_sq_norm]
    rw [norm_sq_expansion, norm_sq_eq_3, hip]
    linarith

end spectral_character_approximation.dense_embedding_data.approximation_log_bound
