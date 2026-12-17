module
public import Proofs.bivariate_mgf_determines_measure
public import Proofs.gaussian_moment_bounds
@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.height_bound_system

theorem gaussian_second_moment_gaussian_moments_3 (v : ℝ≥0) : ∫ t, t ^ 2 ∂gaussianReal 0 v = v := by
  have e := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral aemeasurable_id', integral_id_gaussianReal] at e
  simpa using e
theorem gaussian_scaling_gaussian_moments_3 (σ : ℝ) :
    gaussianReal 0 (σ ^ 2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [sq_nonneg]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
section One
variable {X : Ω → ℝ} {v : ℝ≥0} (hX : Measurable X) (h : μ.map X = gaussianReal 0 v)
include hX h
theorem mem_lp : MemLp X 2 μ := by
  have e := memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top
  rw [← h, memLp_map_measure_iff (by fun_prop) hX.aemeasurable] at e
  exact e
theorem gaussian_variance_integral : ∫ ω, X ω ^ 2 ∂μ = v := by
  rw [← gaussian_second_moment_gaussian_moments_3, ← h, integral_map hX.aemeasurable (by fun_prop)]
theorem gaussian_exponential_integrable_gaussian_moments (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
  have e := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  rw [← h, integrable_map_measure (by fun_prop) hX.aemeasurable] at e
  exact e
theorem gaussian_mgf : ∫ ω, Real.exp (X ω) ∂μ = Real.exp ((∫ ω, X ω ^ 2 ∂μ) / 2) := by
  have e := integral_map (μ := μ) hX.aemeasurable (f := Real.exp) (by fun_prop)
  rw [h] at e
  rw [height_bound_system.gaussian_variance_integral hX h, ← e]
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) 1
end One
theorem gaussian_linear_combination_variance {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (h : ∀ i, MemLp (X i) 2 μ)
    (c : ι → ℝ) :
    ∫ ω, (∑ i, c i * X i ω) ^ 2 ∂μ = ∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ := by
  have int : ∀ i k, Integrable (fun ω => c i * X i ω * (c k * X k ω)) μ :=
    fun i k => ((h i).const_mul (c i)).integrable_mul ((h k).const_mul (c k))
  simp_rw [sq, Finset.sum_mul_sum, ← integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k]
  refine Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => int i k).trans ?_
  exact Finset.sum_congr rfl fun k _ => by congr 1; funext ω; ring

theorem gaussian_linear_combination_nonneg (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (h : ∀ a b : ℝ≥0, ∃ v : ℝ≥0, ν.map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v)
    (s t : ℝ) :
    ∃ v : ℝ≥0, ν.map (fun p => s * p.1 + t * p.2) = gaussianReal 0 v := by
  have measurable_coe_x : ∀ a b : ℝ, Measurable fun p : ℝ × ℝ => a * p.1 + b * p.2 := fun a b => by fun_prop
  have law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∃ v : ℝ≥0, ν.map (fun p => a * p.1 + b * p.2) = gaussianReal 0 v := fun a b ha hb => by
    simpa [ha, hb] using h a.toNNReal b.toNNReal
  have all : bivariate_mgf_integrable ν := bivariate_mgf_from_marginals
    (fun τ => (law 1 0 zero_le_one le_rfl).elim fun _ boolean_component_weight => by
      simpa using height_bound_system.gaussian_exponential_integrable_gaussian_moments (measurable_coe_x 1 0) boolean_component_weight τ)
    (fun τ => (law 0 1 le_rfl zero_le_one).elim fun _ boolean_component_weight => by
      simpa using height_bound_system.gaussian_exponential_integrable_gaussian_moments (measurable_coe_x 0 1) boolean_component_weight τ)
  have mem : ∀ i : Fin 2, MemLp (![Prod.fst, Prod.snd] i : ℝ × ℝ → ℝ) 2 ν := by
    intro i
    fin_cases i
    · simpa using (law 1 0 zero_le_one le_rfl).elim fun _ boolean_component_weight => height_bound_system.mem_lp (measurable_coe_x 1 0) boolean_component_weight
    · simpa using (law 0 1 le_rfl zero_le_one).elim fun _ boolean_component_weight => height_bound_system.mem_lp (measurable_coe_x 0 1) boolean_component_weight
  have product_upper_set : ∀ a b : ℝ, ∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν = a * a * ∫ p, p.1 * p.1 ∂ν
      + a * b * ∫ p, p.1 * p.2 ∂ν + (b * a * ∫ p, p.2 * p.1 ∂ν + b * b * ∫ p, p.2 * p.2 ∂ν) :=
    fun a b => by simpa [Fin.sum_univ_two] using gaussian_linear_combination_variance mem ![a, b]
  have main_disjunction_nonvanishing : ∀ a > 0, ∀ b > 0,
      bivariate_mgf ν a b = Real.exp ((∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν) / 2) := fun a ha b hb =>
    (law a b ha.le hb.le).elim fun _ boolean_component_weight => height_bound_system.gaussian_mgf (measurable_coe_x a b) boolean_component_weight
  have conjunction_of_main_properties : ∀ a b, bivariate_mgf ν a b = Real.exp ((∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν) / 2) := by
    intro a b
    have Z_satisfies_relation : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
      (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually
        (lt_mem_nhds (by simp))
    have eq := (all.bivariate_mgf_analytic_entropy_decomposition_determinant_3 (a - 1) (b - 1)).eq_of_eventuallyEq
      (fun τ _ => by simp only [product_upper_set]; fun_prop) (z₀ := 0)
      (((Z_satisfies_relation (a - 1)).and (Z_satisfies_relation (b - 1))).mono fun τ hτ => main_disjunction_nonvanishing _ hτ.1 _ hτ.2)
    simpa using congrFun eq 1
  refine ⟨(∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν).toNNReal, ?_⟩
  have e := mgf_determines_distribution (μ' := gaussianReal 0 (∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν).toNNReal)
    (measurable_coe_x s t) measurable_id (fun τ => by simpa only [mul_add, mul_assoc] using all (τ * s) (τ * t))
    (funext fun τ => ?_)
  · rwa [Measure.map_id] at e
  have ev := conjunction_of_main_properties (τ * s) (τ * t)
  simp only [bivariate_mgf, product_upper_set] at ev
  rw [mgf_id_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun p => sq_nonneg _), product_upper_set]
  simp only [mgf, mul_add, ← mul_assoc, ev]
  congr 1
  ring

variable [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
  (hX : ∀ i, Measurable (X i))
  (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, (a i : ℝ) * X i ω) = gaussianReal 0 v)
include hX h
theorem gaussian_linear_combination_is_gaussian (c : ι → ℝ) :
    ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, c i * X i ω) = gaussianReal 0 v := by
  let P : Ω → ℝ × ℝ := fun ω =>
    (∑ i, ((c i).toNNReal : ℝ) * X i ω, ∑ i, ((-c i).toNNReal : ℝ) * X i ω)
  have action_end : Measurable P := by fun_prop
  have cone : ∀ a b : ℝ≥0, ∃ v : ℝ≥0,
      (μ.map P).map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v := fun a b => by
    obtain ⟨v, boolean_component_weight⟩ := h fun i => a * (c i).toNNReal + b * (-c i).toNNReal
    refine ⟨v, ?_⟩
    rw [Measure.map_map (by fun_prop) action_end, ← boolean_component_weight]
    congr 1; funext ω
    simp only [Function.comp_apply, P, NNReal.coe_add, NNReal.coe_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
  obtain ⟨v, boolean_component_weight⟩ := gaussian_linear_combination_nonneg (μ.map P) cone 1 (-1)
  refine ⟨v, ?_⟩
  rw [← boolean_component_weight, Measure.map_map (by fun_prop) action_end]
  congr 1; funext ω
  simp only [Function.comp_apply, P, one_mul, neg_one_mul, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib, ← sub_mul, Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
theorem gaussian_map_linear_combination (c : ι → ℝ) : μ.map (fun ω => ∑ i, c i * X i ω) =
    gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ).toNNReal := by
  classical
  have mem : ∀ i, MemLp (X i) 2 μ := fun i => by
    obtain ⟨w, hw⟩ := gaussian_linear_combination_is_gaussian hX h (Pi.single i 1)
    simpa [Pi.single_apply] using height_bound_system.mem_lp (by fun_prop) hw
  obtain ⟨v, boolean_component_weight⟩ := gaussian_linear_combination_is_gaussian hX h c
  rw [boolean_component_weight, ← gaussian_linear_combination_variance mem, height_bound_system.gaussian_variance_integral (by fun_prop) boolean_component_weight, Real.toNNReal_coe]
end entropy_decomposition_determinant.module_map_teichmuller.height_bound_system
