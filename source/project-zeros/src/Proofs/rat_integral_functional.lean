module
public import Proofs.galois_ideal_height_bound
import Proofs.matrix_map_height
import Proofs.step_integral_lattice
import Proofs.step_integral_minimizer
import Proofs.step_function_lattice_metric
import Proofs.subobject_sup_inf_closure
import Proofs.submodule_measure_validity
import Proofs.restriction_contraction
import Proofs.step_membership_equivariance
import Proofs.parallelogram_law_distance

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem valid_implies_integrable_step (hy : h.finite_step_range_condition y) : Integrable fun a => h.normalized_degree (y.step a) := submodule_measure_validity.valid_implies_integrable_step h hy

theorem functional_nonneg (hy : h.finite_step_range_condition y) : 0 ≤ h.rat_integral_def y := submodule_measure_validity.functional_nonneg h hy

theorem functional_zero : h.rat_integral_def 0 = 0 := submodule_measure_validity.functional_zero h

theorem functional_invariant_under_W (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hy : h.finite_step_range_condition y) : h.rat_integral_def (h.W.cyclic_permutation g y) = h.rat_integral_def y := submodule_measure_validity.functional_invariant_under_W h g hy

theorem measure_scales_under_smul (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.rat_integral_def ((ξ • y).translate_step c) = ξ * h.rat_integral_def y :=
  submodule_measure_validity.measure_scales_under_smul h ξ c y

theorem exists_depth_n_exact_extension (hy : h.finite_step_range_condition y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.rat_integral_def (y.quantize_step δ θ hδ) ≤ h.rat_integral_def y := submodule_measure_validity.exists_depth_n_exact_extension h hy hδ

theorem norm_of_trunc_le (hy : h.finite_step_range_condition y) (a : ℝ≥0) : h.rat_integral_def (y.is_rat_trunc a) ≤ h.rat_integral_def y := submodule_measure_validity.norm_of_trunc_le h hy a

theorem admissible_under_W_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (h.W.cyclic_permutation g y) := submodule_measure_validity.admissible_under_W_action h g hy

theorem smul_trunc_preserves_validity (ξ : ℝ≥0) (c : ℝ) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition ((ξ • y).translate_step c) := submodule_measure_validity.smul_trunc_preserves_validity h ξ c hy

theorem admissible_under_perturbation {δ θ : ℝ} (hδ : 0 < δ) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (y.quantize_step δ θ hδ) := submodule_measure_validity.admissible_under_perturbation h hδ hy

theorem field_ext_rat_closed_under_add_nnreal (a : ℝ≥0) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (y.is_rat_trunc a) := submodule_measure_validity.field_ext_rat_closed_under_add_nnreal h a hy

theorem subadditivity_of_evaluation (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) : h.finite_step_range_condition (y ⊞₂ z) := submodule_measure_validity.subadditivity_of_evaluation h hy hz

namespace IsRat
variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' :=
  submodule_measure_validity.mono hr hR hB

theorem zero_2 : h.IsRat 0 0 0 := submodule_measure_validity.zero_2

theorem cyclic_permutation (hr : h.IsRat y R B) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : h.IsRat (h.W.cyclic_permutation g y) R B := submodule_measure_validity.cyclic_permutation hr g

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := submodule_measure_validity.smul hr c

theorem is_rat_of (hy : h.finite_step_range_condition y) (hR : step_function_threshold_probabilistic_independence_bounds y R) : h.IsRat y.is_rat_of (R + |y.step_mean|) (h.rat_integral_def y) := submodule_measure_validity.is_rat_of hy hR

theorem is_rat_trunc (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.is_rat_trunc a).is_rat_of (a + |(y.is_rat_trunc a).step_mean|) B := submodule_measure_validity.is_rat_trunc hr a

theorem quantize_step (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.finite_step_range_condition w ∧ step_function_periodic_bounded w δ R' ∧ h.rat_integral_def w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.step_mean| ≤ 2 * δ :=
  submodule_measure_validity.quantize_step hr hδ hR

end IsRat

end Ext

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : place_type_measure_minkowski_constructions L) {y z : h.W.M.F}

theorem restriction_commutes_with_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) : h.field_map p (h.W.cyclic_permutation g y) = (h.A.res p.1.P).cyclic_permutation g (h.field_map p y) :=
  restriction_element_map.restriction_commutes_with_map h p g y

theorem restriction_preserves_invariants (y : h.W.M.F) : (h.field_map p y).step_mean = y.step_mean ∧ norm_from_origin (h.field_map p y) = norm_from_origin y :=
  restriction_element_map.restriction_preserves_invariants h p y

theorem restriction_is_contraction (y z : h.W.M.F) : dist (h.field_map p y) (h.field_map p z) ≤ dist y z :=
  restriction_element_map.restriction_is_contraction h p y z

theorem field_ext_map_preserves_and {δ R : ℝ} :
    (step_function_threshold_probabilistic_independence_bounds y R → step_function_threshold_probabilistic_independence_bounds (h.field_map p y) R) ∧ (step_function_periodic_bounded y δ R → step_function_periodic_bounded (h.field_map p y) δ R) :=
  restriction_element_map.field_ext_map_preserves_and h p

theorem res_map_compatibility (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.is_admissible_path_admissible_path_inner_product) : h.field_map p (h.W.F x) = (h.A.res p.1.P).F x :=
  restriction_element_map.res_map_compatibility h p x hx

theorem equivariant_linear_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) :
    (h.pair_equiv_fin_mul p).base_point (h.W.cyclic_permutation g y) = (h.universal_parametrization_main p).map_X_group_action_on_points g ((h.pair_equiv_fin_mul p).base_point y) :=
  equivariant_group_action_distance.equivariant_linear_map h p g y

theorem S_b_invariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (z : h.W.M.F) (n : (h.pair_equiv_fin_mul p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    (h.pair_equiv_fin_mul p).b (h.W.cyclic_permutation g z) ((h.universal_parametrization_main p).map_X_group_action_on_points g n) = (h.pair_equiv_fin_mul p).b z n :=
  equivariant_group_action_distance.S_b_invariant h p g z n

theorem pl_preserves_distance {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.is_admissible_path_admissible_path_inner_product) (hx' : x'.is_admissible_path_admissible_path_inner_product) :
    dist ((h.pair_equiv_fin_mul p).base_point (h.W.F x)) ((h.pair_equiv_fin_mul p).base_point (h.W.F x')) = dist (h.W.F x).is_rat_of (h.W.F x').is_rat_of :=
  equivariant_group_action_distance.pl_preserves_distance h p hx hx'

theorem distance_bound_by_bilinear_form (y z : h.W.M.F) : inner_product_form y.is_rat_of z.is_rat_of ≤ (h.pair_equiv_fin_mul p).b y ((h.pair_equiv_fin_mul p).base_point z) :=
  equivariant_group_action_distance.distance_bound_by_bilinear_form h p y z

theorem monotonicity_under_prime_map (y z : h.W.M.F) : inner_product_form y.is_rat_of z.is_rat_of ≤ inner_product_form (h.field_map p y).is_rat_of (h.field_map p z).is_rat_of :=
  equivariant_group_action_distance.monotonicity_under_prime_map h p y z

theorem parallelogram_law_bound (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) {R : ℝ} (hR : 0 < R) :
    dist (h.field_map p (y ⊞₂ z)) (h.field_map p y ⊞₂ h.field_map p z) ^ 2 +
        2 * (inner_product_form (h.field_map p y).is_rat_of (h.field_map p z).is_rat_of - inner_product_form y.is_rat_of z.is_rat_of) = 8 * R * h.local_cross_term p y z R :=
  metric_distance_parallelogram_law.parallelogram_law_bound h p hy hz hR

theorem product_approximation_with_prime_weights {supported_by_K_only : ℝ} (hB : h.joint_deficiency_lower_bound supported_by_K_only) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : place_type_measure_minkowski_constructions L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.finite_step_range_condition (y' ⊞₂ z') ∧ step_function_threshold_probabilistic_independence_bounds (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.rat_integral_def (y' ⊞₂ z') ≤ B + B' + supported_by_K_only * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (place_type_measure_minkowski_constructions L), ∑ q ∈ T, f q * h.normalized_log_norm_field_ext_galois_submodule q ≤ B + B' + supported_by_K_only * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.field_map q (y' ⊞₂ z')) (h.field_map q y' ⊞₂ h.field_map q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.field_map q y') (h.field_map q z') ^ 2 + 8 * S * f q :=
  metric_distance_parallelogram_law.product_approximation_with_prime_weights h hB hy hz hδ hR hR'

end masking_structure

end additive_combinatorics_sieve.Field
