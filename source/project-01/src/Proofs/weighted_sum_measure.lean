module

public import Proofs.empty_module_16
import Proofs.clamp_integral_convergence
import Proofs.gaussian_charfun_convergence
import Proofs.quadratic_dual_integrability

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

def weighted_finset_structure.approximation_conditions_one_point_action_gl_transform (W : ℕ → weighted_finset_structure) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def weighted_finset_structure.ad_equiv_t_scalar_action (W : weighted_finset_structure) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section arithmetic_geometry_heights
open ProbabilityTheory gaussian_triangular_measure_convergence
variable (W : weighted_finset_structure) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem weighted_sum_measurable : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem weighted_sum_is_probability_measure : IsProbabilityMeasure (W.ad_equiv_t_scalar_action μ) := by
  unfold weighted_finset_structure.ad_equiv_t_scalar_action
  infer_instance

private theorem identity_memLp2 (h2 : MemLp id 2 μ) : MemLp id 2 (W.ad_equiv_t_scalar_action μ) := by
  rw [weighted_finset_structure.ad_equiv_t_scalar_action, memLp_map_measure_iff aestronglyMeasurable_id (weighted_sum_measurable W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).const_smul (W.w c)

private theorem char_fun_dual_product_formula_entropy_decomposition_determinant_2 (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.ad_equiv_t_scalar_action μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [← Finset.prod_coe_sort, charFunDual_apply, weighted_finset_structure.ad_equiv_t_scalar_action,
    integral_map (weighted_sum_measurable W).aemeasurable (by fun_prop)]
  simp_rw [charFun_map_eq_charFunDual_smul, charFunDual_apply, ← integral_fintype_prod_eq_prod, map_sum,
    Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp

private theorem mean_zero_implies_dual_mean_zero (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  have hint : Integrable (fun z : ℝ × ℝ => z) μ := h2.integrable one_le_two
  rw [L.integral_comp_comm hint, h0, map_zero]

private theorem second_moment_preservation (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.ad_equiv_t_scalar_action μ = ∫ z, L z ^ 2 ∂μ := by
  have hL (c : W.s) : MemLp (fun z => W.w c * L z) 2 μ := (strong_dual_memLp h2 L).const_mul _
  have h_sieve_weight : ∫ ω, ∑ c : W.s, W.w c * L (ω c) ∂Measure.pi (fun _ : W.s => μ) = 0 := by
    have hint (c : W.s) : Integrable (fun ω : W.s → ℝ × ℝ => W.w c * L (ω c)) (Measure.pi fun _ : W.s => μ) :=
      ((hL c).comp_measurePreserving (measurePreserving_eval (fun _ : W.s => μ) c)).integrable one_le_two
    rw [integral_finsetSum _ fun c _ => hint c]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [integral_const_mul, integral_comp_eval (μ := fun _ : W.s => μ) (f := L) (by fun_prop),
      mean_zero_implies_dual_mean_zero h2 h0, mul_zero]
  have h_homogeneous_2 : Var[fun ω => ∑ c : W.s, W.w c * L (ω c); Measure.pi fun _ : W.s => μ] =
      ∑ c : W.s, W.w c ^ 2 * Var[L; μ] := by
    simpa only [Finset.sum_fn, variance_const_mul] using variance_sum_pi hL
  rw [variance_of_integral_eq_zero (Measurable.aemeasurable (by fun_prop)) h_sieve_weight, ← Finset.sum_mul,
    Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul,
    variance_of_integral_eq_zero (by fun_prop) (mean_zero_implies_dual_mean_zero h2 h0 L)] at h_homogeneous_2
  rw [weighted_finset_structure.ad_equiv_t_scalar_action, integral_map (weighted_sum_measurable W).aemeasurable (by fun_prop), ← h_homogeneous_2]
  simp

private theorem char_fun_convergence_to_gaussian {W : ℕ → weighted_finset_structure} (hW : weighted_finset_structure.approximation_conditions_one_point_action_gl_transform W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).ad_equiv_t_scalar_action μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : AEMeasurable L μ := L.continuous.aemeasurable
  have hL2 : MemLp id 2 (μ.map L) := (memLp_map_measure_iff aestronglyMeasurable_id hL).2 (strong_dual_memLp h2 L)
  have l_pos : ∫ x, x ∂μ.map L = 0 := by
    rw [integral_map hL (by fun_prop), mean_zero_implies_dual_mean_zero h2 h0]
  have ho := charfun_gaussian_approximation_gaussian_triangular_measure_convergence_2 (μ.map L) hL2 l_pos
  rw [integral_map hL (by fun_prop)] at ho
  have hw : ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, |(W i).w c| ≤ ε := fun ε hε =>
    (hW ε hε).mono fun i hi c hc => (abs_of_pos ((W i).pos c hc)).trans_le (hi c hc)
  simpa only [char_fun_dual_product_formula_entropy_decomposition_determinant_2] using lindeberg_product_convergence_gaussian_triangular_measure_convergence_2 (fun i => (W i).sq) hw norm_charFun_le_one
    (integral_nonneg fun z => sq_nonneg (L z)) ho

end arithmetic_geometry_heights

theorem weighted_finset_structure.approximation_conditions_one_point_action_gl_transform.weierstrass_approximation_theorem {W : ℕ → weighted_finset_structure} (hW : weighted_finset_structure.approximation_conditions_one_point_action_gl_transform W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).ad_equiv_t_scalar_action μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hq, hr⟩ := gaussian_triangular_measure_convergence.nonneg_quadratic_factorization fun s t =>
    (integral_nonneg fun z => sq_nonneg _).trans_eq (gaussian_triangular_measure_convergence.integral_linear_combination_squared_gaussian_triangular_measure_convergence h2 s t)
  refine ⟨p, q, r, hp, hq, hr, fun f C hf hC => ?_⟩
  have (i : ℕ) : IsProbabilityMeasure ((W i).ad_equiv_t_scalar_action μ) := weighted_sum_is_probability_measure (W i)
  have hchar (L : StrongDual ℝ (ℝ × ℝ)) : Tendsto (fun i => charFunDual ((W i).ad_equiv_t_scalar_action μ) L) atTop
      (𝓝 (charFunDual (gaussian_triangular_measure_convergence.gaussian_triangular_measure p q r) L)) := by
    have hQ : (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 = ∫ z, L z ^ 2 ∂μ := by
      rw [integral_congr_ae (ae_of_all _ fun z => congrArg (· ^ 2) (gaussian_triangular_measure_convergence.dual_expansion L z)),
        gaussian_triangular_measure_convergence.integral_linear_combination_squared_gaussian_triangular_measure_convergence h2, ← hp, ← hq, ← hr]
      ring
    rw [gaussian_triangular_measure_convergence.charFunDual_triangular_gaussian, hQ]
    exact char_fun_convergence_to_gaussian hW h2 h0 L
  have hbound (i : ℕ) : ∫ z, f z ^ 2 ∂(W i).ad_equiv_t_scalar_action μ ≤ 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ)) := by
    have h₁ : ∫ z, z.1 ^ 2 ∂(W i).ad_equiv_t_scalar_action μ = ∫ z, z.1 ^ 2 ∂μ :=
      second_moment_preservation (W i) h2 h0 (ContinuousLinearMap.fst ℝ ℝ ℝ)
    have h₂ : ∫ z, z.2 ^ 2 ∂(W i).ad_equiv_t_scalar_action μ = ∫ z, z.2 ^ 2 ∂μ :=
      second_moment_preservation (W i) h2 h0 (ContinuousLinearMap.snd ℝ ℝ ℝ)
    rw [← h₁, ← h₂]
    exact gaussian_triangular_measure_convergence.integral_sq_bound_linear_growth (identity_memLp2 (W i) h2) hf hC
  rw [← gaussian_triangular_measure_convergence.gaussian_triangular_integral_change_of_vars p q r hf]
  exact gaussian_triangular_measure_convergence.convergence_of_integrals_via_clamping (gaussian_triangular_measure_convergence.char_fun_convergence_implies_integral_convergence hchar) hf
    (fun i => gaussian_triangular_measure_convergence.memLp_of_continuous_linear_growth (identity_memLp2 (W i) h2) hf hC)
    (gaussian_triangular_measure_convergence.memLp_of_continuous_linear_growth (gaussian_triangular_measure_convergence.gaussian_triangular_memLp_id p q r) hf hC) hbound

end entropy_decomposition_determinant
