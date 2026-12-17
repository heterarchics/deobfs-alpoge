module

public import Proofs.empty_module_15
public import Proofs.empty_module_4
public import Proofs.gaussian_measure_approximation
import Proofs.gaussian_measure_props
import Proofs.gaussian_integral_characterization
import Proofs.convex_stieltjes_moments

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.gaussian_map_distance_preservation
open normed_smul_metric_space
universe u

theorem gaussian_real_map_fst_eq_scaled (p q r : ℝ) : (gaussian_triangular_measure p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  have fst := Measure.map_fst_prod (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
  rw [measure_univ, one_smul] at fst
  rw [gaussian_triangular_measure, Measure.map_map measurable_fst (by fun_prop), ← fst, Measure.map_map (by fun_prop) measurable_fst,
    fst]
  rfl

theorem step_function_integral_formula {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} (hm : M.top_val = 1) (y : M.F) {y' : M.F}
    (h0 : y'.step_mean = 0) (ϑ : ℝ) :
    integrated_counting_function (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y) (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure y y' := by
  have snd := step_function_structure_entropy_decomposition_determinant.pair_snd_integrable y y'
  have crt_truncation_map : Integrable (fun p : ℝ × ℝ => p.2 + ϑ) (step_function_structure_entropy_decomposition_determinant.joint_step_measure y y') := snd.add (integrable_const ϑ)
  have defect_at_b : Integrable (fun p : ℝ × ℝ => max (p.1 - p.2 - ϑ) 0) (step_function_structure_entropy_decomposition_determinant.joint_step_measure y y') :=
    call_option_measure_moments.integrable_prod_x ((step_function_structure_entropy_decomposition_determinant.pair_fst_integrable y y').sub snd) ϑ
  have split : ∀ p : ℝ × ℝ, max p.1 (p.2 + ϑ) = (p.2 + ϑ) + max (p.1 - p.2 - ϑ) 0 := fun p => by
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [two_point_integral_formula hm, split]
  rw [integral_add crt_truncation_map defect_at_b, integral_add snd (integrable_const ϑ), ← step_function_structure_entropy_decomposition_determinant.y_mean_via_measure, h0, integral_const,
    step_function_structure_entropy_decomposition_determinant.coupling_real_univ_eq_total, finite_strict_complete_distance.val_eq_M_val, hm, one_smul, zero_add]

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} {Q : path_x N → Prop}
  {F : path_x N → M.F} (h : intersection_formula Q F) {I : Finset N} {x x' : path_x N}
include h

theorem exists_decomposition_of_distance (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') :
    ∃ q r, step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x') = gaussian_triangular_measure x.norm q r ∧ path_x.distance_x I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have cs := path_x.inner_cauchy_schwarz_admissible_path_inner_product hc.1 hc.2.1
  rw [← hc.1.norm_sq_eq_inner_admissible_path_inner_product, ← hc.2.1.norm_sq_eq_inner_admissible_path_inner_product] at cs
  obtain ⟨-, h₂, h₃⟩ := pullback_limit_convergence.sqrt_decomposition_identity_pullback_limit_convergence_2 (sq_nonneg _) (sq_nonneg _) cs
  rw [Real.sqrt_sq x.norm_nonneg_schneider_lakserman_estimate] at h₂ h₃
  refine ⟨_, _, step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => (quadrant_measure_formula _ _ _ a b).trans
    (h I x x' hx hx' hc _ _ _ hc.1.norm_sq_eq_inner_admissible_path_inner_product h₂ (h₃.trans hc.2.1.norm_sq_eq_inner_admissible_path_inner_product) a b).symm, ?_⟩
  rw [path_x.inner_polarization_admissible_path_inner_product hc.1 hc.2.1, ← hc.1.norm_sq_eq_inner_admissible_path_inner_product, ← hc.2.1.norm_sq_eq_inner_admissible_path_inner_product]
  linear_combination 2 * h₂ - h₃

theorem lift_dist_eq_dist (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') :
    dist (F x) (F x') = path_x.distance_x I x x' := by
  obtain ⟨q, r, law, sq⟩ := exists_decomposition_of_distance h hx hx' hc
  refine (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).1 ?_
  rw [step_function_structure_entropy_decomposition_determinant.rep_distance_squared, law, variance_of_difference, ← sq, path_x.distance_x]

theorem F_image_is_scaled_gaussian (hx : Q x) (hI : x.is_valid_path I) : (F x).C_measure_equals = (gaussianReal 0 1).map fun z => x.norm * z := by
  have self := hI.scaling_preserves_relation_admissible_path_inner_product one_pos one_pos
  rw [path_x.scalar_one_action_id] at self
  obtain ⟨q, r, law, -⟩ := exists_decomposition_of_distance h hx hx self
  rw [step_function_structure_entropy_decomposition_determinant.C_measure_equals, law, gaussian_real_map_fst_eq_scaled]

theorem F_image_has_zero_mean (hx : Q x) (hI : x.is_valid_path I) : (F x).step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, F_image_is_scaled_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem F_variance_equals_norm (hx : Q x) (hI : x.is_valid_path I) : norm_from_origin (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := 1)
  refine (sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) x.norm_nonneg_schneider_lakserman_estimate).1 ?_
  rw [step_function_structure_entropy_decomposition_determinant.second_moment_eq_integral_sq, F_image_is_scaled_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem step_norm_identity (hx : Q x) (hI : x.is_valid_path I) (b : ℝ) : finite_strict_complete_distance.log_cubed_bound ((F x).step b) = gaussian_tail_probability_entropy_decomposition_determinant x.norm b := by
  rw [← finite_strict_complete_distance.val_unfold, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, F_image_is_scaled_gaussian h hx hI, gaussian_integral_characterization.gaussian_scaled_real_cdf_upper]

theorem B_F_zero (h₀ : Q path_x.zero_2) : F path_x.zero_2 = 0 :=
  norm_eq_zero_iff_normed_cone_structure.1 ((F_variance_equals_norm h h₀ (path_x.is_mono (I := ∅))).trans path_x.norm_zero_admissible_path_inner_product_2)

theorem up_n_eq_low_iff (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') : inner_product_form (F x) (F x') = path_x.step_repr_inner_product_formula I x x' := by
  rw [inner_product_form, F_variance_equals_norm h hx hc.1, F_variance_equals_norm h hx' hc.2.1, lift_dist_eq_dist h hx hx' hc, path_x.inner_polarization_admissible_path_inner_product hc.1 hc.2.1, hc.1.norm_sq_eq_inner_admissible_path_inner_product,
    hc.2.1.norm_sq_eq_inner_admissible_path_inner_product]
  ring

theorem scaling_commutes_with_embedding (hQ : closed_property Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) : F (x.loc_scale ξ) = ξ • F x := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have chain := hI.scaling_preserves_relation_admissible_path_inner_product pos one_pos
  have reduced_matrix_construction := hI.inner_smul_same_element pos one_pos
  rw [path_x.scalar_one_action_id] at chain reduced_matrix_construction
  refine gaussian_integral_characterization.norm_eq_scalar_mul_implies_proportional ?_ ?_
  · rw [F_variance_equals_norm h (hQ.scale hx pos) (hI.loc_scale pos), F_variance_equals_norm h hx hI, (hQ.plus hx).norm_smul_admissible_path_inner_product_2 pos]
  · rw [lift_dist_eq_dist h (hQ.scale hx pos) hx chain, reduced_matrix_construction, F_variance_equals_norm h hx hI]

theorem F_step_function_integral_identity (hm : M.top_val = 1) (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') (ϑ : ℝ) :
    integrated_step_function F (zeta_function_structure.computable_pair_computable_function_closure_5_2 x x' ϑ) = ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ := by
  obtain ⟨q, r, law, sq⟩ := exists_decomposition_of_distance h hx hx' hc
  rw [← call_option_integral_formula sq, ← law, ← step_function_integral_formula hm _ (F_image_has_zero_mean h hx' hc.2.1), integral_equiv_reindex]
  simp only [zeta_function_structure.computable_pair_computable_function_closure_5_2, apply_ite F]

theorem F_additive_decomposition_gaussian_map_distance_preservation_2 {w y z : path_x N} (hw : Q w) (hy : Q y) (hz : Q z) (weight_value_nonzero_at : path_x.comparable_admissible_path_inner_product I w y)
    (wz : path_x.comparable_admissible_path_inner_product I w z) (yz : path_x.comparable_admissible_path_inner_product I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.is_valid_path I → path_x.step_repr_inner_product_formula I w u = ϱ * path_x.step_repr_inner_product_formula I z u + path_x.step_repr_inner_product_formula I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have ww := add w weight_value_nonzero_at.1
  have eval_mv_poly_map := add y weight_value_nonzero_at.2.1
  have int_mv_polynomial_eval := add z wz.2.1
  rw [path_x.inner_symmetric I z w, path_x.inner_symmetric I y w] at ww
  rw [path_x.inner_symmetric I y z] at int_mv_polynomial_eval
  have box : norm_from_origin ((ϱ • F z) ⊞₂ F y) ^ 2 = path_x.step_repr_inner_product_formula I w w := by
    rw [norm_add_sq_x, norm_smul_normed_cone_structure, mul_pow, bregman_smul_left, F_variance_equals_norm h hz yz.2.1, F_variance_equals_norm h hy yz.1, up_n_eq_low_iff h hz hy yz.symm,
      yz.1.norm_sq_eq_inner_admissible_path_inner_product, yz.2.1.norm_sq_eq_inner_admissible_path_inner_product, ww, eval_mv_poly_map, int_mv_polynomial_eval]
    ring
  refine midpoint_eq_of_diam_bound (le_of_eq ((sq_eq_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 ?_)) (le_of_eq ?_)
  · rw [box, F_variance_equals_norm h hw weight_value_nonzero_at.1, weight_value_nonzero_at.1.norm_sq_eq_inner_admissible_path_inner_product]
  · rw [box, bregman_smul_right, up_n_eq_low_iff h hw hz wz, up_n_eq_low_iff h hw hy weight_value_nonzero_at, ww]

end entropy_decomposition_determinant.gaussian_map_distance_preservation
