module

public import Proofs.step_exp_approximation
public import Proofs.bivariate_mgf_determines_measure

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : finite_generation_bound E E}
  (h : gaussian_convexity_structure r) {ρ : relation_data_indexed_norm_entropy_fiber r} (W : parameter_conditions ρ)
include h

theorem step_scaling_property (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (threshold_time h W (y • e)).step b = (threshold_time h W e).step (b / y) := by
  rw [step_equals_read, step_equals_read, ← scalar_mult_homogeneity _ e hy (b / y), mul_div_cancel₀ b hy.ne']

theorem gaussian_pair_scaled_map (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (threshold_time h W (s • ξ)) (threshold_time h W (t • η)) =
      (step_function_structure_entropy_decomposition_determinant.joint_step_measure (threshold_time h W ξ) (threshold_time h W η)).map fun p => (s * p.1, t * p.2) := by
  refine step_function_structure_entropy_decomposition_determinant.joint_measure_uniqueness _ _ fun a b => ?_
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    step_scaling_property h W ξ hs, step_scaling_property h W η ht, ← step_function_structure_entropy_decomposition_determinant.joint_cdf_quadrant_formula]
  congr 1
  ext p
  simp [Prod.le_def, div_le_iff₀' hs, div_le_iff₀' ht]

theorem gaussian_scaled_pushforward (e : E) {y : ℝ} (hy : 0 < y) :
    (threshold_time h W (y • e)).measure_m_equals_opaque_constant = (threshold_time h W e).measure_m_equals_opaque_constant.map (y * ·) := by
  refine step_function_structure_entropy_decomposition_determinant.marginal_measure_uniqueness _ fun a => ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, step_scaling_property h W e hy,
    ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step]
  congr 1
  ext x
  simp [div_le_iff₀' hy]

theorem gaussian_negation_symmetry (e : E) : (threshold_time h W (-e)).measure_m_equals_opaque_constant = (threshold_time h W e).measure_m_equals_opaque_constant.map fun x => -x := by
  have low : ∀ b, (threshold_time h W e).measure_m_equals_opaque_constant.real (Iio b) = 1 - computable_list_tail ρ e b := fun b => by
    rw [step_function_structure_entropy_decomposition_determinant.real_iio_eq_total_minus_step, sub_unit_eq_one_gaussian_measure_step_approximation h, step_equals_read, read_unit_val_equals]
  have pre : ∀ c, (fun x : ℝ => -x) ⁻¹' Ici c = Iic (-c) := fun c => by
    ext x
    simp
  apply measure_equality_from_tail_bounds <;> intro c c' hc <;>
    rw [map_measureReal_apply measurable_neg measurableSet_Ici, pre, real_on_Ici_equals]
  · calc computable_list_tail ρ (-e) c' ≤ 1 - computable_list_tail ρ e (-c) := by
          have := shifted_sum_le_one h ρ e (neg_lt_neg hc)
          rw [neg_neg] at this
          linarith
      _ = _ := (low _).symm
      _ ≤ _ := measureReal_mono Iio_subset_Iic_self
  · calc _ ≤ (threshold_time h W e).measure_m_equals_opaque_constant.real (Iio (-c)) :=
          measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))
      _ ≤ computable_list_tail ρ (-e) c := by
          have := symmetric_lower_bound h ρ e (-c)
          rw [neg_neg] at this
          linarith [low (-c)]

theorem gaussian_laplace_transform_linnorm (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(threshold_time h W e).measure_m_equals_opaque_constant =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ e : E, ∀ t > (0 : ℝ), ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(threshold_time h W e).measure_m_equals_opaque_constant =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := gaussian_integral_exp_gaussian_measure_step_approximation_3 h W (t • e)
    rwa [gaussian_scaled_pushforward h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul,
      Real.norm_of_nonneg ht.le] at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (-t) (neg_pos.2 ht)
    rw [gaussian_negation_symmetry, lintegral_map (by fun_prop) (by fun_prop), norm_neg, neg_mul,
      neg_sq] at this
    simpa using this
  · simp
  · exact pos e t ht

theorem gaussian_exp_integrable_gaussian_measure_step_approximation_3 (e : E) (t : ℝ) :
    Integrable (fun x => Real.exp (t * x)) (threshold_time h W e).measure_m_equals_opaque_constant :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
    (.of_forall fun _ => (Real.exp_pos _).le)).1 (by simp [gaussian_laplace_transform_linnorm])

theorem gaussian_moment_generating_function (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(threshold_time h W e).measure_m_equals_opaque_constant = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (Real.exp_pos _).le)
    (by fun_prop), gaussian_laplace_transform_linnorm, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem gaussian_is_scaled_standard (e : E) : (threshold_time h W e).measure_m_equals_opaque_constant = (gaussianReal 0 1).map (‖e‖ * ·) := by
  have := mgf_determines_distribution (μ := (threshold_time h W e).measure_m_equals_opaque_constant) (μ' := gaussianReal 0 1) (X := id)
    (Y := (‖e‖ * ·)) measurable_id (by fun_prop) (gaussian_exp_integrable_gaussian_measure_step_approximation_3 h W e) (by
      ext t
      simp only [mgf, id, ← mul_assoc, gaussian_moment_generating_function, gaussian_mgf_formula])
  rwa [Measure.map_id] at this

theorem gaussian_mean_zero (e : E) : (threshold_time h W e).step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, gaussian_is_scaled_standard, integral_map (by fun_prop) (by fun_prop), integral_const_mul,
    integral_id_gaussianReal, mul_zero]

theorem gaussian_step_infimum (ξ η : E) (a b : ℝ) : (threshold_time h W ξ).step a ⊓ (threshold_time h W η).step b =
    W.read Unit (ρ.index_var ξ a ⟨0, 0⟩ ⊓ ρ.index_var η b ⟨0, 0⟩) := by
  rw [step_equals_read, step_equals_read, read_inf_distributes W (lower_bound_K _ _ _ _) (fiber_count_zero_upper_bound _ _ _ _)
    (lower_bound_K _ _ _ _) (fiber_count_zero_upper_bound _ _ _ _)]

theorem gaussian_addition_pushforward (ξ η : E) :
    (threshold_time h W (ξ + η)).measure_m_equals_opaque_constant = (step_function_structure_entropy_decomposition_determinant.joint_step_measure (threshold_time h W ξ) (threshold_time h W η)).map fun p => p.1 + p.2 :=
  step_function_structure_entropy_decomposition_determinant.subadditive_step_coupling_identity (fun a b => by
      rw [gaussian_step_infimum, step_equals_read]
      exact (W.read Unit).monotone (h.rho_inf_additivity ρ ξ η 0 a b))
    (by simp [gaussian_mean_zero])

theorem gaussian_product_laplace_exponential (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    bivariate_mgf (step_function_structure_entropy_decomposition_determinant.joint_step_measure (threshold_time h W ξ) (threshold_time h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := gaussian_moment_generating_function h W (s • ξ + t • η) 1
  rw [gaussian_addition_pushforward, gaussian_pair_scaled_map h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa [bivariate_mgf] using this

theorem product_gaussian_has_integrable_mgf (ξ η : E) : bivariate_mgf_integrable (step_function_structure_entropy_decomposition_determinant.joint_step_measure (threshold_time h W ξ) (threshold_time h W η)) := by
  refine bivariate_mgf_from_marginals (fun s => ?_) (fun t => ?_)
  · have := gaussian_exp_integrable_gaussian_measure_step_approximation_3 h W ξ s
    rwa [← step_function_structure_entropy_decomposition_determinant.joint_measure_fst_marginal_eq _ (threshold_time h W η), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this
  · have := gaussian_exp_integrable_gaussian_measure_step_approximation_3 h W η t
    rwa [← step_function_structure_entropy_decomposition_determinant.product_measure_snd_eq_second (threshold_time h W ξ), integrable_map_measure (by fun_prop)
      (by fun_prop)] at this

theorem gaussian_product_decomposition_identity (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : step_function_structure_entropy_decomposition_determinant.joint_step_measure (threshold_time h W ξ) (threshold_time h W η) = gaussian_triangular_measure p q s := by
  refine bivariate_measure_uniqueness_from_mgf (product_gaussian_has_integrable_mgf h W ξ η) (gaussian_bivariate_mgf_integrable p q s) fun a ha b hb => ?_
  rw [gaussian_product_laplace_exponential h W ξ η ha hb, gaussian_bivariate_mgf_formula, norm_add_sq_real, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  linear_combination (-a ^ 2) * hp - 2 * a * b * hq - b ^ 2 * hs

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation
