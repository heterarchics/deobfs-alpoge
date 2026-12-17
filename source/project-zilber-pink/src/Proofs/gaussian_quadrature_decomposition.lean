module

public import Proofs.empty_module_10
public import Proofs.empty_module_2
public import Proofs.quadrant_measure_gaussian
import Proofs.gaussian_measure_convergence
import Proofs.gaussian_hinge_integral
import Proofs.convex_integral_squeeze

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant.gaussian_map_distance_preservation
open normed_smul_metric_space
universe u

theorem fst_map_eq_scaled_gaussian (p q r : ℝ) :
    (gaussian_triangular_measure p q r).map Prod.fst = (gaussianReal 0 1).map fun z => p * z := by
  rw [gaussian_triangular_measure, Measure.map_map measurable_fst (by fun_prop),
    show (Prod.fst ∘ fun z : ℝ × ℝ => (p * z.1, q * z.1 + r * z.2)) = (fun z => p * z) ∘ Prod.fst
      from rfl,
    ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem integral_max_identity {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K} (hm : M.lift_sum_formula = 1) (y : M.F)
    {y' : M.F} (h0 : y'.step_mean = 0) (ϑ : ℝ) :
    integrated_counting_function (fun (_ : Unit) (_ : Bool) => 1) (fun b => if b then y' else y)
      (fun b => if b then ϑ else 0) =
      ϑ + ∫ p, max (p.1 - p.2 - ϑ) 0 ∂step_function_structure_entropy_decomposition_determinant.joint_step_measure y y' := by
  have hX : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (step_function_structure_entropy_decomposition_determinant.joint_step_measure y y') :=
    (step_function_structure_entropy_decomposition_determinant.pair_fst_integrable y y').sub (step_function_structure_entropy_decomposition_determinant.pair_snd_integrable y y')
  have pt : (fun p : ℝ × ℝ => max p.1 (p.2 + ϑ)) = fun p => p.2 + ϑ + max (p.1 - p.2 - ϑ) 0 :=
    by
    funext p; rw [max_def, max_def]; split_ifs <;> linarith
  rw [binary_max_integral_formula hm, pt, integral_add (f := fun p : ℝ × ℝ => p.2 + ϑ)
    ((step_function_structure_entropy_decomposition_determinant.pair_snd_integrable y y').add (integrable_const ϑ))
    (call_option_measure_moments.integrable_sign_function hX ϑ), integral_add (step_function_structure_entropy_decomposition_determinant.pair_snd_integrable y y') (integrable_const ϑ),
    ← step_function_structure_entropy_decomposition_determinant.y_mean_via_measure y y', h0, integral_const, step_function_structure_entropy_decomposition_determinant.product_measure_real_univ_eq_base, finite_strict_complete_distance.val_eq_M_val, hm]
  simp

variable {N : Type} [class_with_size_at_least_two N] [DecidableEq N] {K : Type} [Field K] {M : finite_strict_complete_distance.{u} K}
  {Q : path_x N → Prop} {F : path_x N → M.F} (h : intersection_formula Q F) {I : Finset N} {x x' : path_x N}
include h

theorem exists_decomposition_sq_norm (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') :
    ∃ q r, step_function_structure_entropy_decomposition_determinant.joint_step_measure (F x) (F x') = gaussian_triangular_measure x.norm q r ∧
      path_x.distance_x I x x' ^ 2 = (x.norm - q) ^ 2 + r ^ 2 := by
  have hA := hc.1.norm_sq_eq_inner_self_admissible_path_inner_product
  obtain ⟨-, h2, h3⟩ := pullback_limit_convergence.sqrt_decomposition_identity_pullback_limit_convergence_3 (hA ▸ sq_nonneg _)
    (hc.2.1.norm_sq_eq_inner_self_admissible_path_inner_product ▸ sq_nonneg _) (path_x.cauchy_schwarz hc.1 hc.2.1)
  rw [← hA, Real.sqrt_sq (path_x.norm_nonneg_admissible_path_inner_product_3 x)] at h2 h3
  refine ⟨_, _, step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness _ _ fun a b =>
    (Ici_measure_formula _ _ _ a b).trans (h I x x' hx hx' hc _ _ _ hA h2 h3 a b).symm, ?_⟩
  linear_combination path_x.squared_expansion_admissible_path_inner_product hc.1 hc.2.1 + 2 * h2 - hA - h3

theorem dist_low_eq_up (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') :
    dist (F x) (F x') = path_x.distance_x I x x' := by
  obtain ⟨q, r, hl, hd⟩ := exists_decomposition_sq_norm h hx hx' hc
  rw [← sq_eq_sq₀ dist_nonneg (show 0 ≤ path_x.distance_x I x x' from Real.sqrt_nonneg _), step_function_structure_entropy_decomposition_determinant.integral_distance_squared_formula,
    hl, difference_second_moment, hd]

theorem F_map_gaussian (hx : Q x) (hI : x.is_valid_path I) :
    (F x).measure_m_equals_opaque_constant = (gaussianReal 0 1).map fun z => x.norm * z := by
  have hc := hI.of_positive_scalars one_pos one_pos
  rw [path_x.scale_one] at hc
  obtain ⟨q, r, hl, -⟩ := exists_decomposition_sq_norm h hx hx hc
  rw [step_function_structure_entropy_decomposition_determinant.measure_m_equals_opaque_constant, hl, fst_map_eq_scaled_gaussian]

theorem eq_integral_step (hx : Q x) (hI : x.is_valid_path I) : (F x).step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, F_map_gaussian h hx hI, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem eq_norm_x (hx : Q x) (hI : x.is_valid_path I) : p_adic_norm_formula (F x) = x.norm := by
  have second : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa [variance_eq_integral measurable_id'.aemeasurable] using
      variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [← sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (path_x.norm_nonneg_admissible_path_inner_product_3 x), step_function_structure_entropy_decomposition_determinant.second_moment_as_integral, F_map_gaussian h hx hI,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [mul_pow, integral_const_mul, second, mul_one]

theorem step_norm_identity (hx : Q x) (hI : x.is_valid_path I) (b : ℝ) :
    finite_strict_complete_distance.theta_log_map ((F x).step b) = gaussian_tail_probability_entropy_decomposition_determinant x.norm b := by
  rw [← finite_strict_complete_distance.val_unfold, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, F_map_gaussian h hx hI, gaussian_integral_characterization.gaussian_scaled_real_cdf_upper]

theorem B_F_zero_is_zero (h₀ : Q path_x.integrable_zero_2) : F path_x.integrable_zero_2 = 0 := by
  exact norm_eq_zero_iff_normed_cone_structure.1 ((eq_norm_x h h₀ (path_x.monotone_on_empty (I := ∅))).trans path_x.norm_zero_admissible_path_inner_product_3)

theorem invariant_2 (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x') :
    fin_sum_inclusion (F x) (F x') = path_x.pairing_formula_via_coefficients I x x' := by
  rw [fin_sum_inclusion, eq_norm_x h hx hc.1, eq_norm_x h hx' hc.2.1, dist_low_eq_up h hx hx' hc, path_x.squared_expansion_admissible_path_inner_product hc.1 hc.2.1,
    hc.1.norm_sq_eq_inner_self_admissible_path_inner_product, hc.2.1.norm_sq_eq_inner_self_admissible_path_inner_product]
  ring

theorem F_map_scaling (hQ : closed_property Q) (hx : Q x) {ξ : ℝ≥0} (hξ : ξ ≠ 0) :
    F (x.scaling ξ) = ξ • F x := by
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := hQ.plus hx
  have pos : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  have hc := left_kernel_of_one_minus_eps.of_positive_scalars pos one_pos
  have d := left_kernel_of_one_minus_eps.inner_smul_smul_admissible_path_inner_product pos one_pos
  rw [path_x.scale_one] at hc d
  exact gaussian_integral_characterization.norm_scalar_multiple_from_norm_and_distance
    (by rw [eq_norm_x h (hQ.scale hx pos) (left_kernel_of_one_minus_eps.scaling pos), eq_norm_x h hx left_kernel_of_one_minus_eps,
      (hQ.plus hx).norm_smul_admissible_path_inner_product_3 pos])
    (by rw [dist_low_eq_up h (hQ.scale hx pos) hx hc, d, eq_norm_x h hx left_kernel_of_one_minus_eps])

theorem decomposition_gaussian_map_distance_preservation (hm : M.lift_sum_formula = 1) (hx : Q x) (hx' : Q x') (hc : path_x.comparable_admissible_path_inner_product I x x')
    (ϑ : ℝ) :
    integrated_step_function F (zeta_measure_structure.pair_height_add x x' ϑ) = ϑ + gaussian_truncated_expectation (path_x.distance_x I x x') ϑ := by
  obtain ⟨q, r, hl, hd⟩ := exists_decomposition_sq_norm h hx hx' hc
  simp only [eval_eq_integral_decomposition, zeta_measure_structure.pair_height_add, apply_ite F]
  rw [integral_max_identity hm (F x) (eq_integral_step h hx' hc.2.1) ϑ, hl, max_difference_integral_formula hd]

theorem F_additive_decomposition_gaussian_map_distance_preservation_3 {w y z : path_x N} (hw : Q w) (hy : Q y) (hz : Q z)
    (rotated_exponential : path_x.comparable_admissible_path_inner_product I w y) (wz : path_x.comparable_admissible_path_inner_product I w z) (yz : path_x.comparable_admissible_path_inner_product I y z) {ϱ : ℝ≥0}
    (add : ∀ u, u.is_valid_path I →
      path_x.pairing_formula_via_coefficients I w u = ϱ * path_x.pairing_formula_via_coefficients I z u + path_x.pairing_formula_via_coefficients I y u) :
    F w = (ϱ • F z) ⊞₂ F y := by
  have alpha_mul_w_zero := add w rotated_exponential.1
  rw [path_x.symmetry_admissible_path_inner_product I z w, path_x.symmetry_admissible_path_inner_product I y w] at alpha_mul_w_zero
  have box : p_adic_norm_formula ((ϱ • F z) ⊞₂ F y) ^ 2 = path_x.pairing_formula_via_coefficients I w w := by
    rw [norm_sq_expansion, norm_smul_nnreal, inner_smul_left_nnreal, eq_norm_x h hz yz.2.1, eq_norm_x h hy yz.1,
      invariant_2 h hz hy yz.symm]
    linear_combination (ϱ : ℝ) ^ 2 * yz.2.1.norm_sq_eq_inner_self_admissible_path_inner_product + yz.1.norm_sq_eq_inner_self_admissible_path_inner_product - alpha_mul_w_zero - ϱ * add z yz.2.1 -
      add y yz.1 - ϱ * path_x.symmetry_admissible_path_inner_product I y z
  refine op_characterization (le_of_eq ((sq_eq_sq₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _)).1
    (by rw [box, eq_norm_x h hw rotated_exponential.1, rotated_exponential.1.norm_sq_eq_inner_self_admissible_path_inner_product]))) (le_of_eq ?_)
  rw [box, inner_smul_right_normed_cone_structure, invariant_2 h hw hz wz, invariant_2 h hw hy rotated_exponential]
  linear_combination alpha_mul_w_zero

end entropy_decomposition_determinant.gaussian_map_distance_preservation
