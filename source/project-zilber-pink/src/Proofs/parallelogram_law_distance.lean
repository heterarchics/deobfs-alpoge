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
import Proofs.inner_product_boxplus_ops
import Proofs.projection_orth_decomp
import Proofs.step_function_integration_2
import Proofs.ball_truncation_lattice

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.metric_distance_parallelogram_law
open entropy_decomposition_determinant normed_smul_metric_space katet_metric_space probabilistic_independence_bounds

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L) (p : transcendental_witness L) {y z : h.W.M.F}

theorem trivial_sub_count_one : entropy_decomposition_determinant.lift_sum_formula (h.W.M.Sub Unit) = 1 := finite_strict_complete_distance.val_eq_M_val.trans h.W.mass

theorem field_res_sub_unit_eq_one (q : transcendental_witness L) : entropy_decomposition_determinant.lift_sum_formula ((h.A.res q.1.P).M.Sub Unit) = 1 :=
  finite_strict_complete_distance.val_eq_M_val.trans (h.A.res q.1.P).mass

theorem dist_sq_expansion_normed_cone_structure {X : Type*} [MetricSpace X] [normed_smul_metric_space X] (a b : X) :
    dist a b ^ 2 = p_adic_norm_formula a ^ 2 + p_adic_norm_formula b ^ 2 - 2 * fin_sum_inclusion a b := by
  unfold fin_sum_inclusion; ring

theorem parallelogram_law_identity (q : transcendental_witness L) (y z : h.W.M.F) :
    dist (h.field_map q (y ⊞₂ z)) (h.field_map q y ⊞₂ h.field_map q z) ^ 2 +
        2 * (fin_sum_inclusion (h.field_map q y).is_rat_of (h.field_map q z).is_rat_of - fin_sum_inclusion y.is_rat_of z.is_rat_of) =
      2 * (p_adic_norm_formula (h.field_map q y ⊞₂ h.field_map q z).is_rat_of ^ 2 -
        fin_sum_inclusion (h.field_map q (y ⊞₂ z)).is_rat_of (h.field_map q y ⊞₂ h.field_map q z).is_rat_of) := by
  have hW := trivial_sub_count_one h
  have hR := field_res_sub_unit_eq_one h q
  obtain ⟨m1, n1⟩ := restriction_element_map.map_preserves_lattice_configuration_box_element_3 h q y
  obtain ⟨double_poly_map, shift_two⟩ := restriction_element_map.map_preserves_lattice_configuration_box_element_3 h q z
  obtain ⟨ad_J_is_idempotent_cubed, degree_triple⟩ := restriction_element_map.map_preserves_lattice_configuration_box_element_3 h q (y ⊞₂ z)
  have mv : (h.field_map q y ⊞₂ h.field_map q z).step_mean = y.step_mean + z.step_mean := by rw [step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v, m1, double_poly_map]
  have complement_wrt_subalgebra_sup : (h.field_map q (y ⊞₂ z)).step_mean = y.step_mean + z.step_mean := by rw [ad_J_is_idempotent_cubed, step_function_structure_entropy_decomposition_determinant.sup_additivity_of_v]
  have bound_iterated := inner_product_identities.norm_sq_expansion y z
  have k_leq_R_bound := inner_product_identities.norm_sq_expansion (h.field_map q y) (h.field_map q z)
  rw [n1, shift_two] at k_leq_R_bound
  simp only [step_function_structure_entropy_decomposition_determinant.proj_mul_sub hR, step_function_structure_entropy_decomposition_determinant.proj_mul_sub hW, step_function_structure_entropy_decomposition_determinant.proj_norm_sq_decomp hR, mv, complement_wrt_subalgebra_sup, m1, double_poly_map]
  rw [dist_sq_expansion_normed_cone_structure, degree_triple, bound_iterated]
  linear_combination -k_leq_R_bound

theorem parallelogram_law_bound (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) {R : ℝ} (hR : 0 < R) :
    dist (h.field_map p (y ⊞₂ z)) (h.field_map p y ⊞₂ h.field_map p z) ^ 2 +
        2 * (fin_sum_inclusion (h.field_map p y).is_rat_of (h.field_map p z).is_rat_of - fin_sum_inclusion y.is_rat_of z.is_rat_of) = 8 * R * h.local_cross_term p y z R := by
  rw [parallelogram_law_identity, masking_structure.local_cross_term]
  field_simp
  ring

theorem squared_distance_energy_bound (q : transcendental_witness L) (y z : h.W.M.F) :
    dist y z ^ 2 = dist (h.field_map q y) (h.field_map q z) ^ 2 +
      2 * (fin_sum_inclusion (h.field_map q y).is_rat_of (h.field_map q z).is_rat_of - fin_sum_inclusion y.is_rat_of z.is_rat_of) := by
  obtain ⟨m1, n1⟩ := restriction_element_map.map_preserves_lattice_configuration_box_element_3 h q y
  obtain ⟨double_poly_map, shift_two⟩ := restriction_element_map.map_preserves_lattice_configuration_box_element_3 h q z
  rw [step_function_structure_entropy_decomposition_determinant.proj_mul_sub (field_res_sub_unit_eq_one h q), step_function_structure_entropy_decomposition_determinant.proj_mul_sub (trivial_sub_count_one h), m1, double_poly_map]
  unfold fin_sum_inclusion
  rw [n1, shift_two]
  ring

theorem dist_bound_with_defect (hy : h.finite_step_range_condition y) (hz : h.finite_step_range_condition z) {R : ℝ} (hR : 0 < R) :
    0 ≤ h.local_cross_term p y z R ∧
      dist (h.field_map p (y ⊞₂ z)) (h.field_map p y ⊞₂ h.field_map p z) ^ 2 ≤ 8 * R * h.local_cross_term p y z R ∧
        dist y z ^ 2 ≤ dist (h.field_map p y) (h.field_map p z) ^ 2 + 8 * R * h.local_cross_term p y z R := by
  have e := parallelogram_law_bound h p hy hz hR
  have i := equivariant_group_action_distance.distance_monotonicity_under_map h p y z
  have d := squared_distance_energy_bound h p y z
  have s := sq_nonneg (dist (h.field_map p (y ⊞₂ z)) (h.field_map p y ⊞₂ h.field_map p z))
  have z_sub_x_ne_zero : 0 ≤ 8 * R * h.local_cross_term p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 z_sub_x_ne_zero, by linarith, by linarith⟩

theorem constrained_set_nonneg (hy : h.finite_step_range_condition y) : 0 ≤ h.conductor_sum y := by
  unfold Ext.conductor_sum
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

def trivial_valuation_valuation_lipschitz_support_properties : h.geometric_data := ⟨∅, fun _ => chain_of_boxes.o, fun q => (h.valuation_subring_from_prime_ideal_valuation_galois_descent q).rank_zero_eq_zero⟩

theorem trivial_filter_eval (x : h.W.M.F) : h.corrected_integral_def (trivial_valuation_valuation_lipschitz_support_properties h) x = h.conductor_sum x := by
  simp [masking_structure.corrected_integral_def, trivial_valuation_valuation_lipschitz_support_properties]

theorem product_approximation_with_prime_weights {supported_by_K_only : ℝ} (hB : h.triangle_and_distance_bounds supported_by_K_only) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : transcendental_witness L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.finite_step_range_condition (y' ⊞₂ z') ∧ step_function_threshold_probabilistic_independence_bounds (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.conductor_sum (y' ⊞₂ z') ≤ B + B' + supported_by_K_only * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (transcendental_witness L), ∑ q ∈ T, f q * h.normalized_log_norm_field_ext_galois_submodule q ≤ B + B' + supported_by_K_only * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.field_map q (y' ⊞₂ z')) (h.field_map q y' ⊞₂ h.field_map q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.field_map q y') (h.field_map q z') ^ 2 + 8 * S * f q := by
  have hW := trivial_sub_count_one h
  have r_nonneg : 0 ≤ R := hy.range.power_six_bound hW
  have hS : 0 < S := by linarith
  obtain ⟨y', successor_x, my, h_bound_97, vanishing_on_invertible_R_matrices, -⟩ := submodule_measure_validity.quantize_step hy hδ (le_refl (R + 2 * δ))
  obtain ⟨z', frobenius_lift_degree_bound_result, lifting_with_ring_hom, h_height_pair_u_one, mk_derivative_from_leibniz, -⟩ := submodule_measure_validity.quantize_step hz hδ (le_refl (R' + 2 * δ))
  have fb := constrained_set_closed_under_addition h successor_x frobenius_lift_degree_bound_result
  have key : ∀ s : Finset (transcendental_witness L), h.conductor_sum (y' ⊞₂ z') + ∑ q ∈ s, h.normalized_log_norm_field_ext_galois_submodule q * h.local_cross_term q y' z' S ≤
      h.conductor_sum y' + h.conductor_sum z' + supported_by_K_only * S * Real.log (2 * S / δ) := by
    intro s
    have k := hB y' z' δ S hδ (by linarith) successor_x frobenius_lift_degree_bound_result (radius_monotonicity_metric_distance_parallelogram_law h my hR) (radius_monotonicity_metric_distance_parallelogram_law h lifting_with_ring_hom hR')
      (trivial_valuation_valuation_lipschitz_support_properties h) s (by intro _ _ _ hq; simp [trivial_valuation_valuation_lipschitz_support_properties] at hq)
    simpa only [trivial_filter_eval] using k
  refine ⟨y', z', fun q => h.local_cross_term q y' z' S, vanishing_on_invertible_R_matrices, mk_derivative_from_leibniz, fb, ?_, ?_, fun q => (dist_bound_with_defect h q successor_x frobenius_lift_degree_bound_result hS).1,
    ?_, fun q => (dist_bound_with_defect h q successor_x frobenius_lift_degree_bound_result hS).2⟩
  · have e : R + R' + 4 * δ = R + 2 * δ + (R' + 2 * δ) := by ring
    rw [e]
    exact my.2.box lifting_with_ring_hom.2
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
