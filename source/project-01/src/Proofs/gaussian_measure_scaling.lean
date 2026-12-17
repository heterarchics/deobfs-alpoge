module

public import Proofs.step_function_exp_bound
public import Proofs.bivariate_mgf_measure

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : finite_gen_and_algebraic_trivial E E}
  (h : gaussian_space_structure r) {ρ : relation_data_indexed_norm_entropy_fiber r} (W : parameter_conditions ρ)
include h

theorem gaussian_step_scaling (e : E) {y : ℝ} (hy : 0 < y) (b : ℝ) :
    (step_three h W (y • e)).step b = (step_three h W e).step (b / y) := by
  rw [step_equals_read, step_equals_read, ← gaussian_integral_scale_invariant ρ e hy, mul_div_cancel₀ b hy.ne']

theorem gaussian_product_scaling (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    step_function_structure_entropy_decomposition_determinant.joint_step_measure (step_three h W (s • ξ)) (step_three h W (t • η)) =
      (step_function_structure_entropy_decomposition_determinant.joint_step_measure (step_three h W ξ) (step_three h W η)).map fun p => (s * p.1, t * p.2) :=
  step_function_structure_entropy_decomposition_determinant.pair_measure_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), gaussian_step_scaling h W ξ hs,
      gaussian_step_scaling h W η ht, ← step_function_structure_entropy_decomposition_determinant.pair_measure_quadrant_formula]
    congr 1
    ext p
    simp only [mem_preimage, mem_prod, mem_Ici, div_le_iff₀' hs, div_le_iff₀' ht]

theorem gaussian_marginal_scaling (e : E) {y : ℝ} (hy : 0 < y) : (step_three h W (y • e)).ad_equiv_t_scalar_action = (step_three h W e).ad_equiv_t_scalar_action.map (y * ·) :=
  step_function_structure_entropy_decomposition_determinant.unique_by_step _ fun b => by
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, gaussian_step_scaling h W e hy, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step]
    congr 1
    ext x
    simp [div_le_iff₀' hy]

theorem gaussian_marginal_negation (e : E) : (step_three h W (-e)).ad_equiv_t_scalar_action = (step_three h W e).ad_equiv_t_scalar_action.map fun x => -x := by
  have tail_neg : ∀ c, ((step_three h W e).ad_equiv_t_scalar_action.map fun x => -x).real (Ici c) = (step_three h W e).ad_equiv_t_scalar_action.real (Iic (-c)) :=
    fun c => by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Ici]
      congr 1
      ext x
      simp
  have lower : ∀ b, (step_three h W e).ad_equiv_t_scalar_action.real (Iio b) = 1 - computable_list_tail ρ e b := fun b => by
    rw [step_function_structure_entropy_decomposition_determinant.real_iio_eq_total_minus_step, sub_unit_measure_total_is_one h, step_equals_read, read_unit_equals]
  refine measure_equality_from_Ici_interleaving (fun c c' hc => ?_) fun c c' hc => ?_
  · have := gaussian_rel_value_strict_upper_bound h ρ e (neg_lt_neg hc)
    rw [neg_neg] at this
    rw [real_Ici_equals, tail_neg]
    exact le_trans (by rw [lower]; linarith) (measureReal_mono Iio_subset_Iic_self)
  · have := gaussian_rel_value_symmetric_lower_bound h ρ e (-c)
    rw [neg_neg] at this
    rw [real_Ici_equals, tail_neg]
    exact (measureReal_mono (Iic_subset_Iio.2 (neg_lt_neg hc))).trans (by rw [lower]; linarith)

theorem gaussian_laplace_transform_ennreal (e : E) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(step_three h W e).ad_equiv_t_scalar_action = ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := by
  have pos : ∀ (e : E) {t : ℝ}, 0 < t → ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂(step_three h W e).ad_equiv_t_scalar_action =
      ENNReal.ofReal (Real.exp ((t * ‖e‖) ^ 2 / 2)) := fun e t ht => by
    have := gaussian_integral_exp_gaussian_measure_step_approximation_2 h W (t • e)
    rwa [gaussian_marginal_scaling h W e ht, lintegral_map (by fun_prop) (by fun_prop), norm_smul, Real.norm_of_nonneg ht.le]
      at this
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have := pos (-e) (neg_pos.2 ht)
    rw [gaussian_marginal_negation, lintegral_map (by fun_prop) (by fun_prop)] at this
    simpa using this
  · simp
  · exact pos e ht

theorem gaussian_exp_integrable_gaussian_measure_step_approximation_2 (e : E) (t : ℝ) : Integrable (fun x => Real.exp (t * x)) (step_three h W e).ad_equiv_t_scalar_action :=
  (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ fun _ => (Real.exp_pos _).le)).1
    (by rw [gaussian_laplace_transform_ennreal]; exact ENNReal.ofReal_ne_top)

theorem gaussian_laplace_transform (e : E) (t : ℝ) :
    ∫ x, Real.exp (t * x) ∂(step_three h W e).ad_equiv_t_scalar_action = Real.exp ((t * ‖e‖) ^ 2 / 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (by fun_prop),
    gaussian_laplace_transform_ennreal, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem gaussian_marginal_is_scaled_standard (e : E) : (step_three h W e).ad_equiv_t_scalar_action = (gaussianReal 0 1).map (‖e‖ * ·) := by
  refine Measure.map_id.symm.trans (mgf_determines_pushforward_measure measurable_id (by fun_prop) (gaussian_exp_integrable_gaussian_measure_step_approximation_2 h W e)
    (funext fun t => ?_))
  simp only [mgf, id, ← mul_assoc]
  rw [gaussian_laplace_transform, standard_gaussian_mgf]

theorem gaussian_mean_is_zero (e : E) : (step_three h W e).step_mean = 0 := by
  rw [step_function_structure_entropy_decomposition_determinant.step_mean, gaussian_marginal_is_scaled_standard, integral_map (by fun_prop) (by fun_prop), integral_const_mul, integral_id_gaussianReal,
    mul_zero]

theorem gaussian_step_infimum_formula (ξ η : E) (a b : ℝ) : (step_three h W ξ).step a ⊓ (step_three h W η).step b =
    W.read Unit (ρ.index_var ξ a ⟨0, 0⟩ ⊓ ρ.index_var η b ⟨0, 0⟩) :=
  (read_preserves_meet W (lower_bound_gaussian_measure_step_approximation ρ _ _ _) (fiber_count_zero_upper_bound ρ _ _ _) (lower_bound_gaussian_measure_step_approximation ρ _ _ _) (fiber_count_zero_upper_bound ρ _ _ _)).symm

theorem gaussian_marginal_additivity (ξ η : E) :
    (step_three h W (ξ + η)).ad_equiv_t_scalar_action = (step_function_structure_entropy_decomposition_determinant.joint_step_measure (step_three h W ξ) (step_three h W η)).map fun p => p.1 + p.2 := by
  refine step_function_structure_entropy_decomposition_determinant.inf_step_eq_convolution_mass (fun a b => ?_) (by simp [gaussian_mean_is_zero])
  rw [gaussian_step_infimum_formula, step_equals_read]
  exact (W.read Unit).mono (h.rho_inf_additivity ρ ξ η 0 a b)

theorem gaussian_kernel_exp_formula (ξ η : E) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    bivariate_mgf (step_function_structure_entropy_decomposition_determinant.joint_step_measure (step_three h W ξ) (step_three h W η)) s t = Real.exp (‖s • ξ + t • η‖ ^ 2 / 2) := by
  have := gaussian_laplace_transform h W (s • ξ + t • η) 1
  rw [gaussian_marginal_additivity, gaussian_product_scaling h W ξ η hs ht, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)] at this
  simpa only [one_mul, bivariate_mgf] using this

theorem gaussian_kernel_pair_property (ξ η : E) : bivariate_mgf_finite (step_function_structure_entropy_decomposition_determinant.joint_step_measure (step_three h W ξ) (step_three h W η)) := by
  refine bivariate_mgf_finite_from_marginals (fun s => ?_) fun t => ?_
  · have := gaussian_exp_integrable_gaussian_measure_step_approximation_2 h W ξ s
    rw [← step_function_structure_entropy_decomposition_determinant.coupling_fst_map_eq _ (step_three h W η)] at this
    exact this.comp_measurable measurable_fst
  · have := gaussian_exp_integrable_gaussian_measure_step_approximation_2 h W η t
    rw [← step_function_structure_entropy_decomposition_determinant.coupling_snd_map_eq (step_three h W ξ)] at this
    exact this.comp_measurable measurable_snd

theorem gaussian_kernel_decomposition (ξ η : E) {p q s : ℝ} (hp : p ^ 2 = ‖ξ‖ ^ 2) (hq : p * q = inner ℝ ξ η)
    (hs : q ^ 2 + s ^ 2 = ‖η‖ ^ 2) : step_function_structure_entropy_decomposition_determinant.joint_step_measure (step_three h W ξ) (step_three h W η) = gaussian_triangular_measure p q s := by
  refine bivariate_measure_uniqueness_from_positive_mgf (gaussian_kernel_pair_property h W ξ η) (correlated_gaussian_mgf_finite p q s) fun a ha b hb => ?_
  rw [gaussian_kernel_exp_formula h W ξ η ha hb, correlated_gaussian_mgf_formula, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, ← hp, ← hq, ← hs, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  congr 2
  ring

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.gaussian_measure_step_approximation
