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
import Proofs.inner_product_boxplus_ops
import Proofs.projection_orth_decomp
import Proofs.step_function_integration
import Proofs.ball_truncation_lattice

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.metric_distance_parallelogram_law
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : place_type_measure_minkowski_constructions L) {y z : h.W.M.F}

theorem trivial_sub_count_one : entropy_decomposition_determinant.top_val (h.W.M.Sub Unit) = 1 := finite_strict_complete_distance.val_eq_M_val.trans h.W.mass

theorem field_res_sub_unit_eq_one (q : place_type_measure_minkowski_constructions L) : entropy_decomposition_determinant.top_val ((h.A.res q.1.P).M.Sub Unit) = 1 :=
  finite_strict_complete_distance.val_eq_M_val.trans (h.A.res q.1.P).mass

theorem dist_sq_expansion_normed_cone_structure {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (a b : X) :
    dist a b ^ 2 = norm_from_origin a ^ 2 + norm_from_origin b ^ 2 - 2 * inner_product_form a b := by
  unfold inner_product_form; ring

theorem parallelogram_law_identity (q : place_type_measure_minkowski_constructions L) (y z : h.W.M.F) :
    dist (h.field_map q (y ⊞₂ z)) (h.field_map q y ⊞₂ h.field_map q z) ^ 2 +
        2 * (inner_product_form (h.field_map q y).is_rat_of (h.field_map q z).is_rat_of - inner_product_form y.is_rat_of z.is_rat_of) =
      2 * (norm_from_origin (h.field_map q y ⊞₂ h.field_map q z).is_rat_of ^ 2 -
        inner_product_form (h.field_map q (y ⊞₂ z)).is_rat_of (h.field_map q y ⊞₂ h.field_map q z).is_rat_of) := by
  have hW := trivial_sub_count_one h
  have hR := field_res_sub_unit_eq_one h q
  obtain ⟨m1, n1⟩ := restriction_element_map.restriction_preserves_invariants h q y
  obtain ⟨double_poly_map, composite_ceil⟩ := restriction_element_map.restriction_preserves_invariants h q z
  obtain ⟨implication_chain_3, degree_triple⟩ := restriction_element_map.restriction_preserves_invariants h q (y ⊞₂ z)
  have mv : (h.field_map q y ⊞₂ h.field_map q z).step_mean = y.step_mean + z.step_mean := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, m1, double_poly_map]
  have complement_wrt_subalgebra_sup : (h.field_map q (y ⊞₂ z)).step_mean = y.step_mean + z.step_mean := by rw [implication_chain_3, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
  have choice_2_aI1_n1_le_k0_2T := inner_product_identities.norm_sq_expansion y z
  have choice_a_n1_bound := inner_product_identities.norm_sq_expansion (h.field_map q y) (h.field_map q z)
  rw [n1, composite_ceil] at choice_a_n1_bound
  simp only [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hR, step_function_structure_entropy_decomposition_determinant.proj_mul_sub hW, step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hR, mv, complement_wrt_subalgebra_sup, m1, double_poly_map]
  rw [dist_sq_expansion_normed_cone_structure, degree_triple, choice_2_aI1_n1_le_k0_2T]
  linear_combination -choice_a_n1_bound

theorem parallelogram_law_bound (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) {R : ℝ} (hR : 0 < R) :
    dist (h.field_map p (y ⊞₂ z)) (h.field_map p y ⊞₂ h.field_map p z) ^ 2 +
        2 * (inner_product_form (h.field_map p y).is_rat_of (h.field_map p z).is_rat_of - inner_product_form y.is_rat_of z.is_rat_of) = 8 * R * h.local_cross_term p y z R := by
  rw [parallelogram_law_identity, masking_structure.local_cross_term]
  field_simp
  ring

theorem squared_distance_energy_bound (q : place_type_measure_minkowski_constructions L) (y z : h.W.M.F) :
    dist y z ^ 2 = dist (h.field_map q y) (h.field_map q z) ^ 2 +
      2 * (inner_product_form (h.field_map q y).is_rat_of (h.field_map q z).is_rat_of - inner_product_form y.is_rat_of z.is_rat_of) := by
  obtain ⟨m1, n1⟩ := restriction_element_map.restriction_preserves_invariants h q y
  obtain ⟨double_poly_map, composite_ceil⟩ := restriction_element_map.restriction_preserves_invariants h q z
  rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub (field_res_sub_unit_eq_one h q), step_function_structure_entropy_decomposition_determinant.proj_mul_sub (trivial_sub_count_one h), m1, double_poly_map]
  unfold inner_product_form
  rw [n1, composite_ceil]
  ring

theorem dist_bound_with_defect (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) {R : ℝ} (hR : 0 < R) :
    0 ≤ h.local_cross_term p y z R ∧
      dist (h.field_map p (y ⊞₂ z)) (h.field_map p y ⊞₂ h.field_map p z) ^ 2 ≤ 8 * R * h.local_cross_term p y z R ∧
        dist y z ^ 2 ≤ dist (h.field_map p y) (h.field_map p z) ^ 2 + 8 * R * h.local_cross_term p y z R := by
  have e := parallelogram_law_bound h p hy hz hR
  have i := equivariant_group_action_distance.monotonicity_under_prime_map h p y z
  have d := squared_distance_energy_bound h p y z
  have s := sq_nonneg (dist (h.field_map p (y ⊞₂ z)) (h.field_map p y ⊞₂ h.field_map p z))
  have z_sub_x_ne_zero : 0 ≤ 8 * R * h.local_cross_term p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 z_sub_x_ne_zero, by linarith, by linarith⟩

theorem constrained_set_nonneg (hy : h.finite_step_range_condition y) : 0 ≤ h.rat_integral_def y := by
  unfold Ext.rat_integral_def
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.nonpositive_under_condition _ (hy.2 a)

theorem constrained_set_closed_under_addition (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) : h.finite_step_range_condition (y ⊞₂ z) :=
  ⟨step_function_structure_entropy_decomposition_determinant.step_range_finite_of_addition hy.1 hz.1, step_function_structure_entropy_decomposition_determinant.step_of_addition_in_closed_set (𝒟 := {U | h.W.sub_module_closure_inductive U})
    (fun s hs hsub => finite_strict_complete_distance.sup_closed_under_property hs hsub) (fun s hs hsub => finite_strict_complete_distance.inf_closed_under_property hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem radius_monotonicity_metric_distance_parallelogram_law {x : h.W.M.F} {δ r S : ℝ} (hx : step_function_periodic_bounded x δ r) (hr : r ≤ S) : step_function_is_staircase x δ S := by
  refine ⟨hx.1, ?_, fun a ha => hx.2.2 a (by linarith)⟩
  have e := x.anti (show -S ≤ -r by linarith)
  rw [hx.2.1] at e
  exact top_unique e

def trivial_valuation_valuation_lipschitz_support_properties : h.geometric_data := ⟨∅, fun _ => filtration_data_field_galois_approximation.o, fun q => (h.pair_equiv_fin_mul q).rank_zero_eq_zero⟩

theorem trivial_filter_eval (x : h.W.M.F) : h.corrected_integral_def (trivial_valuation_valuation_lipschitz_support_properties h) x = h.rat_integral_def x := by
  simp [masking_structure.corrected_integral_def, trivial_valuation_valuation_lipschitz_support_properties]

theorem product_approximation_with_prime_weights {supported_by_K_only : ℝ} (hB : h.joint_deficiency_lower_bound supported_by_K_only) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : place_type_measure_minkowski_constructions L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.finite_step_range_condition (y' ⊞₂ z') ∧ step_function_threshold_probabilistic_independence_bounds (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.rat_integral_def (y' ⊞₂ z') ≤ B + B' + supported_by_K_only * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (place_type_measure_minkowski_constructions L), ∑ q ∈ T, f q * h.normalized_log_norm_field_ext_galois_submodule q ≤ B + B' + supported_by_K_only * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.field_map q (y' ⊞₂ z')) (h.field_map q y' ⊞₂ h.field_map q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.field_map q y') (h.field_map q z') ^ 2 + 8 * S * f q := by
  have hW := trivial_sub_count_one h
  have r_nonneg : 0 ≤ R := hy.range.ball_radius_nonneg_probabilistic_independence_bounds_3 hW
  have hS : 0 < S := by linarith
  obtain ⟨y', successor_x, my, h_bound_104, vanishing_on_invertible_R_matrices, -⟩ := submodule_measure_validity.quantize_step hy hδ (le_refl (R + 2 * δ))
  obtain ⟨z', cubic_polynomial_log_height_main_inequality, substitution_preserves_property, h_height_pair_u_one, decode_integer_from_nat, -⟩ := submodule_measure_validity.quantize_step hz hδ (le_refl (R' + 2 * δ))
  have fb := constrained_set_closed_under_addition h successor_x cubic_polynomial_log_height_main_inequality
  have key : ∀ s : Finset (place_type_measure_minkowski_constructions L), h.rat_integral_def (y' ⊞₂ z') + ∑ q ∈ s, h.normalized_log_norm_field_ext_galois_submodule q * h.local_cross_term q y' z' S ≤
      h.rat_integral_def y' + h.rat_integral_def z' + supported_by_K_only * S * Real.log (2 * S / δ) := by
    intro s
    have k := hB y' z' δ S hδ (by linarith) successor_x cubic_polynomial_log_height_main_inequality (radius_monotonicity_metric_distance_parallelogram_law h my hR) (radius_monotonicity_metric_distance_parallelogram_law h substitution_preserves_property hR')
      (trivial_valuation_valuation_lipschitz_support_properties h) s (by intro _ _ _ hq; simp [trivial_valuation_valuation_lipschitz_support_properties] at hq)
    simpa only [trivial_filter_eval] using k
  refine ⟨y', z', fun q => h.local_cross_term q y' z' S, vanishing_on_invertible_R_matrices, decode_integer_from_nat, fb, ?_, ?_, fun q => (dist_bound_with_defect h q successor_x cubic_polynomial_log_height_main_inequality hS).1,
    ?_, fun q => (dist_bound_with_defect h q successor_x cubic_polynomial_log_height_main_inequality hS).2⟩
  · have e : R + R' + 4 * δ = R + 2 * δ + (R' + 2 * δ) := by ring
    rw [e]
    exact my.2.box substitution_preserves_property.2
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    linarith
  · intro T
    have k := key T
    have hn := constrained_set_nonneg h fb
    have e : ∑ q ∈ T, h.local_cross_term q y' z' S * h.normalized_log_norm_field_ext_galois_submodule q = ∑ q ∈ T, h.normalized_log_norm_field_ext_galois_submodule q * h.local_cross_term q y' z' S :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    linarith

end additive_combinatorics_sieve.Field.metric_distance_parallelogram_law
