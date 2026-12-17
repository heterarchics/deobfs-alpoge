module
public import Proofs.empty_module_10
import Proofs.weak_measure_convergence
import Proofs.gaussian_charfun_approx
import Proofs.gaussian_triangular_measure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
set_option warn.classDefReducibility false
universe u

def weighted_finset_structure.field_sieve_data (W : ℕ → weighted_finset_structure) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def weighted_finset_structure.measure_m_equals_opaque_constant (W : weighted_finset_structure) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section hensel_structure
open ProbabilityTheory gaussian_triangular_measure_convergence
variable (W : weighted_finset_structure) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem weighted_sum_measurable : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem transformed_measure_is_probability : IsProbabilityMeasure (W.measure_m_equals_opaque_constant μ) :=
  (Measure.isProbabilityMeasure_map_iff (weighted_sum_measurable W).aemeasurable).2 inferInstance

private theorem identity_memLp_two (h2 : MemLp id 2 μ) : MemLp id 2 (W.measure_m_equals_opaque_constant μ) := by
  rw [weighted_finset_structure.measure_m_equals_opaque_constant, memLp_map_measure_iff aestronglyMeasurable_id (weighted_sum_measurable W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval _ c)).const_smul (W.w c)

private theorem char_fun_dual_product_formula_entropy_decomposition_determinant_3 (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.measure_m_equals_opaque_constant μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [charFunDual_apply, weighted_finset_structure.measure_m_equals_opaque_constant, integral_map (weighted_sum_measurable W).aemeasurable
    (by fun_prop : Continuous fun v => Complex.exp (L v * Complex.I)).aestronglyMeasurable]
  simp_rw [map_sum, map_smul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
      (fun (c : W.s) z => Complex.exp (((W.w c • L z : ℝ) : ℂ) * Complex.I)),
    ← Finset.prod_coe_sort W.s]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [charFun_map_eq_charFunDual_smul, charFunDual_apply]
  rfl

private theorem zero_mean_dual_integral (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  rw [ContinuousLinearMap.integral_comp_id_comm (h2.integrable one_le_two) L, h0, map_zero]

private theorem second_moment_invariance (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.measure_m_equals_opaque_constant μ = ∫ z, L z ^ 2 ∂μ := by
  have hS := weighted_sum_measurable W
  have hL : Measurable L := L.continuous.measurable
  have := transformed_measure_is_probability W (μ := μ)
  have k_nonneg : ∫ z, z ∂W.measure_m_equals_opaque_constant μ = 0 := by
    rw [weighted_finset_structure.measure_m_equals_opaque_constant, integral_map (f := fun z => z) hS.aemeasurable aestronglyMeasurable_id,
      integral_finsetSum (f := fun (c : W.s) (ω : W.s → ℝ × ℝ) => W.w c • ω c) _ fun c _ =>
      ((h2.comp_measurePreserving (measurePreserving_eval _ c)).integrable one_le_two).smul (W.w c)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← (measurePreserving_eval (fun _ : W.s => μ) c).map_eq,
      integral_map (measurePreserving_eval (fun _ : W.s => μ) c).measurable.aemeasurable
        measurable_id'.aestronglyMeasurable] at h0
    rw [integral_smul, h0, _root_.smul_zero]
  have h_finrank_le_s : (L ∘ fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c) =
      ∑ c : W.s, fun ω => W.w c * L (ω c) := by
    funext ω
    simp [Finset.sum_apply]
  have h_homogeneous : Var[L; W.measure_m_equals_opaque_constant μ] = Var[L; μ] := by
    rw [weighted_finset_structure.measure_m_equals_opaque_constant, variance_map hL.aemeasurable hS.aemeasurable, h_finrank_le_s,
      variance_sum_pi fun c : W.s => (memLp_of_strong_dual h2 L).const_mul (W.w c)]
    simp_rw [variance_const_mul, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul]
  rw [variance_of_integral_eq_zero hL.aemeasurable (zero_mean_dual_integral (identity_memLp_two W h2) k_nonneg L),
    variance_of_integral_eq_zero hL.aemeasurable (zero_mean_dual_integral h2 h0 L)] at h_homogeneous
  simpa using h_homogeneous

private theorem char_fun_converges_gaussian {W : ℕ → weighted_finset_structure} (hW : weighted_finset_structure.field_sieve_data W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).measure_m_equals_opaque_constant μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : Measurable L := L.continuous.measurable
  have : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 ‹_›
  have h_pow_le_n : MemLp id 2 (μ.map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).2 (memLp_of_strong_dual h2 L)
  have rep_in_lattice : ∫ x, x ∂(μ.map L) = 0 :=
    (integral_map (f := fun x : ℝ => x) hL.aemeasurable aestronglyMeasurable_id).trans
      (zero_mean_dual_integral h2 h0 L)
  have boolean_component_weight : ∫ x, x ^ 2 ∂(μ.map L) = ∫ z, L z ^ 2 ∂μ :=
    integral_map hL.aemeasurable (continuous_pow 2).aestronglyMeasurable
  simp_rw [char_fun_dual_product_formula_entropy_decomposition_determinant_3]
  rw [← boolean_component_weight]
  exact lindeberg_product_convergence_gaussian_triangular_measure_convergence_3 (s := fun i => (W i).s) (w := fun i => (W i).w) (fun i => (W i).sq)
    (fun ε hε => (hW ε hε).mono fun i hi c hc => by rw [abs_of_pos ((W i).pos c hc)]; exact hi c hc)
    (fun t => norm_charFun_le_one t) (integral_nonneg fun x => sq_nonneg x)
    (charfun_gaussian_approximation_gaussian_triangular_measure_convergence_3 _ h_pow_le_n rep_in_lattice)

end hensel_structure

theorem weighted_finset_structure.field_sieve_data.multivariate_clt {W : ℕ → weighted_finset_structure} (hW : weighted_finset_structure.field_sieve_data W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).measure_m_equals_opaque_constant μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hpq, hqr⟩ := gaussian_triangular_measure_convergence.nonneg_quadratic_form_factorization fun s t => by
    rw [← gaussian_triangular_measure_convergence.integral_expansion_linear_combination h2 s t]
    exact integral_nonneg fun z => sq_nonneg _
  refine ⟨p, q, r, hp, hpq, hqr, fun f C hf hC => ?_⟩
  have := fun i => transformed_measure_is_probability (W i) (μ := μ)
  have h_w_eq : ∀ L : StrongDual ℝ (ℝ × ℝ), ∫ z, L z ^ 2 ∂μ =
      (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 := fun L => by
    rw [show (fun z => L z ^ 2) = _ from funext fun z => by rw [gaussian_triangular_measure_convergence.dual_expansion L z],
      gaussian_triangular_measure_convergence.integral_expansion_linear_combination h2, ← hp, ← hpq, ← hqr]
    ring
  have h_weighted_integral_zero := gaussian_triangular_measure_convergence.weak_convergence_implies_integral_convergence (ν := fun i => (W i).measure_m_equals_opaque_constant μ)
    (w_measure := gaussian_triangular_measure_convergence.gaussian_triangular_measure p q r) fun L => by
      rw [gaussian_triangular_measure_convergence.char_fun_transformed_gaussian, ← h_w_eq L]
      exact char_fun_converges_gaussian hW h2 h0 L
  rw [← gaussian_triangular_measure_convergence.linear_transform_gaussian_integral p q r hf]
  refine gaussian_triangular_measure_convergence.convergence_of_integrals_under_weak_conv h_weighted_integral_zero hf
    (fun i => gaussian_triangular_measure_convergence.memLp_continuous_linear_growth (identity_memLp_two (W i) h2) hf hC)
    (gaussian_triangular_measure_convergence.memLp_continuous_linear_growth (gaussian_triangular_measure_convergence.gaussian_triangular_memLp_id p q r) hf hC)
    (B := 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ))) fun i => ?_
  have h1 := second_moment_invariance (W i) h2 h0 (.fst ℝ ℝ ℝ)
  have h2' := second_moment_invariance (W i) h2 h0 (.snd ℝ ℝ ℝ)
  simp at h1 h2'
  simpa [h1, h2'] using gaussian_triangular_measure_convergence.integral_bound_linear_growth (identity_memLp_two (W i) h2) hf hC

end entropy_decomposition_determinant
