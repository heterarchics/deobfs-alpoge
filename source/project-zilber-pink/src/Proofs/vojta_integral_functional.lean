module
public import Proofs.galois_ideal_short_vector
import Proofs.matrix_map_height_identities
import Proofs.step_integral_lattice
import Proofs.step_integral_minimizer
import Proofs.step_function_lattice_metric
import Proofs.subobject_sup_inf_closure
import Proofs.submodule_validity_measure
import Proofs.restriction_contraction_properties
import Proofs.step_membership_equiv
import Proofs.parallelogram_law_distance

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem valid_implies_integrable_step (hy : h.finite_step_range_condition y) : Integrable fun a => h.normalized_degree (y.step a) := submodule_measure_validity.valid_implies_integrable_step h hy

theorem functional_nonneg (hy : h.finite_step_range_condition y) : 0 ≤ h.conductor_sum y := submodule_measure_validity.functional_nonneg h hy

theorem functional_zero : h.conductor_sum 0 = 0 := submodule_measure_validity.functional_zero h

theorem functional_invariant_under_W (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hy : h.finite_step_range_condition y) : h.conductor_sum (h.W.map_submodule_by_linear g y) = h.conductor_sum y := submodule_measure_validity.functional_invariant_under_W h g hy

theorem measure_scales_under_smul (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.conductor_sum ((ξ • y).translate_step c) = ξ * h.conductor_sum y :=
  submodule_measure_validity.measure_scales_under_smul h ξ c y

theorem exists_depth_n_exact_extension (hy : h.finite_step_range_condition y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.conductor_sum (y.quantize_step δ θ hδ) ≤ h.conductor_sum y := submodule_measure_validity.exists_depth_n_exact_extension h hy hδ

theorem norm_of_trunc_le (hy : h.finite_step_range_condition y) (a : ℝ≥0) : h.conductor_sum (y.is_rat_trunc a) ≤ h.conductor_sum y := submodule_measure_validity.norm_of_trunc_le h hy a

theorem admissible_under_W_action (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (h.W.map_submodule_by_linear g y) := submodule_measure_validity.admissible_under_W_action h g hy

theorem smul_trunc_preserves_validity (ξ : ℝ≥0) (c : ℝ) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition ((ξ • y).translate_step c) := submodule_measure_validity.smul_trunc_preserves_validity h ξ c hy

theorem admissible_under_perturbation {δ θ : ℝ} (hδ : 0 < δ) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (y.quantize_step δ θ hδ) := submodule_measure_validity.admissible_under_perturbation h hδ hy

theorem field_ext_rat_closed_under_add_nnreal (a : ℝ≥0) (hy : h.finite_step_range_condition y) : h.finite_step_range_condition (y.is_rat_trunc a) := submodule_measure_validity.field_ext_rat_closed_under_add_nnreal h a hy

theorem subadditivity_of_evaluation (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) : h.finite_step_range_condition (y ⊞₂ z) := submodule_measure_validity.subadditivity_of_evaluation h hy hz

namespace IsRat
variable {h} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' :=
  submodule_measure_validity.mono hr hR hB

theorem integrable_zero_2 : h.IsRat 0 0 0 := submodule_measure_validity.integrable_zero_2

theorem map_submodule_by_linear (hr : h.IsRat y R B) (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) : h.IsRat (h.W.map_submodule_by_linear g y) R B := submodule_measure_validity.map_submodule_by_linear hr g

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := submodule_measure_validity.smul hr c

theorem is_rat_of (hy : h.finite_step_range_condition y) (hR : step_function_threshold_probabilistic_independence_bounds y R) : h.IsRat y.is_rat_of (R + |y.step_mean|) (h.conductor_sum y) := submodule_measure_validity.is_rat_of hy hR

theorem is_rat_trunc (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.is_rat_trunc a).is_rat_of (a + |(y.is_rat_trunc a).step_mean|) B := submodule_measure_validity.is_rat_trunc hr a

theorem quantize_step (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.finite_step_range_condition w ∧ step_function_periodic_bounded w δ R' ∧ h.conductor_sum w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.step_mean| ≤ 2 * δ :=
  submodule_measure_validity.quantize_step hr hδ hR

end IsRat

end Ext

namespace masking_structure
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : transcendental_witness L) {y z : h.W.M.F}

theorem restriction_commutes_with_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) : h.field_map p (h.W.map_submodule_by_linear g y) = (h.A.res p.1.P).map_submodule_by_linear g (h.field_map p y) :=
  restriction_element_map.restriction_commutes_with_map h p g y

theorem map_preserves_lattice_configuration_box_element_3 (y : h.W.M.F) : (h.field_map p y).step_mean = y.step_mean ∧ p_adic_norm_formula (h.field_map p y) = p_adic_norm_formula y :=
  restriction_element_map.map_preserves_lattice_configuration_box_element_3 h p y

theorem map_is_lipschitz_one_lattice_configuration_box_element (y z : h.W.M.F) : dist (h.field_map p y) (h.field_map p z) ≤ dist y z :=
  restriction_element_map.map_is_lipschitz_one_lattice_configuration_box_element h p y z

theorem field_ext_map_preserves_and {δ R : ℝ} :
    (step_function_threshold_probabilistic_independence_bounds y R → step_function_threshold_probabilistic_independence_bounds (h.field_map p y) R) ∧ (step_function_periodic_bounded y δ R → step_function_periodic_bounded (h.field_map p y) δ R) :=
  restriction_element_map.field_ext_map_preserves_and h p

theorem res_map_compatibility (x : path_x pair_index_type_entropy_decomposition_determinant) (hx : x.exact_normal_structure) : h.field_map p (h.W.F x) = (h.A.res p.1.P).F x :=
  restriction_element_map.res_map_compatibility h p x hx

theorem equivariant_linear_map (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (y : h.W.M.F) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (h.W.map_submodule_by_linear g y) = (h.universal_parametrization_main p).eval_preserves_domain g ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one y) :=
  equivariant_group_action_distance.equivariant_linear_map h p g y

theorem field_ext_b_invariant (g : exists_renaming_subgroup pair_index_type_entropy_decomposition_determinant) (z : h.W.M.F) (n : (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).T.toadmissible_lattice_structure_entropy_decomposition_determinant_3.X) :
    (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (h.W.map_submodule_by_linear g z) ((h.universal_parametrization_main p).eval_preserves_domain g n) = (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b z n :=
  equivariant_group_action_distance.field_ext_b_invariant h p g z n

theorem distance_preservation_under_projection {x x' : path_x pair_index_type_entropy_decomposition_determinant} (hx : x.exact_normal_structure) (hx' : x'.exact_normal_structure) :
    dist ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (h.W.F x)) ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one (h.W.F x')) = dist (h.W.F x).is_rat_of (h.W.F x').is_rat_of :=
  equivariant_group_action_distance.distance_preservation_under_projection h p hx hx'

theorem distance_bound_by_bilinear_form (y z : h.W.M.F) : fin_sum_inclusion y.is_rat_of z.is_rat_of ≤ (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b y ((h.valuation_subring_from_prime_ideal_valuation_galois_descent p).nonunit_iff_valuation_lt_one z) :=
  equivariant_group_action_distance.distance_bound_by_bilinear_form h p y z

theorem distance_monotonicity_under_map (y z : h.W.M.F) : fin_sum_inclusion y.is_rat_of z.is_rat_of ≤ fin_sum_inclusion (h.field_map p y).is_rat_of (h.field_map p z).is_rat_of :=
  equivariant_group_action_distance.distance_monotonicity_under_map h p y z

theorem parallelogram_law_bound (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) {R : ℝ} (hR : 0 < R) :
    dist (h.field_map p (y ⊞₂ z)) (h.field_map p y ⊞₂ h.field_map p z) ^ 2 +
        2 * (fin_sum_inclusion (h.field_map p y).is_rat_of (h.field_map p z).is_rat_of - fin_sum_inclusion y.is_rat_of z.is_rat_of) = 8 * R * h.local_cross_term p y z R :=
  metric_distance_parallelogram_law.parallelogram_law_bound h p hy hz hR

theorem product_approximation_with_prime_weights {supported_by_K_only : ℝ} (hB : h.triangle_and_distance_bounds supported_by_K_only) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : transcendental_witness L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.finite_step_range_condition (y' ⊞₂ z') ∧ step_function_threshold_probabilistic_independence_bounds (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.conductor_sum (y' ⊞₂ z') ≤ B + B' + supported_by_K_only * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (transcendental_witness L), ∑ q ∈ T, f q * h.normalized_log_norm_field_ext_galois_submodule q ≤ B + B' + supported_by_K_only * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.field_map q (y' ⊞₂ z')) (h.field_map q y' ⊞₂ h.field_map q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.field_map q y') (h.field_map q z') ^ 2 + 8 * S * f q :=
  metric_distance_parallelogram_law.product_approximation_with_prime_weights h hB hy hz hδ hR hR'

end masking_structure

end additive_combinatorics_sieve.Field
