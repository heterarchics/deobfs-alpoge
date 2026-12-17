module
public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology BoundedContinuousFunction
noncomputable section
namespace entropy_decomposition_determinant.gaussian_triangular_measure_convergence

section h_section_7
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : ℕ → Measure E} {w_measure : Measure E}
  [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure w_measure]

theorem weak_convergence_implies_integral_convergence
    (h : ∀ L : StrongDual ℝ E, Tendsto (fun i => charFunDual (ν i) L) atTop (𝓝 (charFunDual w_measure L)))
    (g : E →ᵇ ℝ) : Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂w_measure)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E →L[ℝ] F := (toEuclidean : E ≃L[ℝ] F)
  have he : Measurable e := e.continuous.measurable
  have hp : ∀ ρ : Measure E, IsProbabilityMeasure ρ → IsProbabilityMeasure (ρ.map e) :=
    fun ρ _ => (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 ‹_›
  let μ : ℕ → ProbabilityMeasure F := fun i => ⟨(ν i).map e, hp _ inferInstance⟩
  have hμ : Tendsto μ atTop (𝓝 ⟨w_measure.map e, hp _ inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    simpa only [μ, ProbabilityMeasure.coe_mk, charFun_eq_charFunDual_toDualMap, charFunDual_map]
      using h _
  have key := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
    (g.compContinuous ⟨_, (toEuclidean : E ≃L[ℝ] F).symm.continuous⟩)
  simp only [μ, ProbabilityMeasure.coe_mk] at key
  rw [integral_map he.aemeasurable (by fun_prop), funext fun i => integral_map he.aemeasurable
    (by fun_prop)] at key
  simpa [e, BoundedContinuousFunction.compContinuous_apply] using key

end h_section_7

section section_name_19

def step_indicator_diff_orthogonal_pair_lattice_steps (R a : ℝ) : ℝ := max (-R) (min R a)

theorem clamp_abs_le_entropy_decomposition_determinant {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : |step_indicator_diff_orthogonal_pair_lattice_steps R a| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem truncation_error_bound_gaussian_triangular_measure_convergence {R : ℝ} (hR : 0 < R) (a : ℝ) : |a - step_indicator_diff_orthogonal_pair_lattice_steps R a| ≤ a ^ 2 / R := by
  rw [le_div_iff₀ hR]; unfold step_indicator_diff_orthogonal_pair_lattice_steps
  rcases le_or_gt a R with h | h
  · rw [min_eq_right h]; rcases le_or_gt (-R) a with h' | h'
    · simp [max_eq_right h']; positivity
    · rw [max_eq_left h'.le, abs_of_neg (by linarith)]; nlinarith
  · rw [min_eq_left h.le, max_eq_right (by linarith), abs_of_pos (by linarith)]; nlinarith

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → ℝ}

def bounded_continuous_clamp (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) : E →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => step_indicator_diff_orthogonal_pair_lattice_steps R (f z)) (continuous_const.max (continuous_const.min hf)) R
    fun z => clamp_abs_le_entropy_decomposition_determinant hR (f z)

theorem integral_truncation_error (hf : Continuous f) {R : ℝ} (hR : 0 < R) (ρ : Measure E)
    [IsProbabilityMeasure ρ] (h2 : MemLp f 2 ρ) :
    |∫ z, f z ∂ρ - ∫ z, bounded_continuous_clamp hf hR.le z ∂ρ| ≤ (∫ z, f z ^ 2 ∂ρ) / R := by
  have hi := h2.integrable one_le_two; have hc := (bounded_continuous_clamp hf hR.le).integrable ρ
  rw [← integral_sub hi hc, ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hi.sub hc).abs
    (h2.integrable_sq.div_const R) fun z => truncation_error_bound_gaussian_triangular_measure_convergence hR (f z))

theorem convergence_of_integrals_under_weak_conv {ν : ℕ → Measure E} {w_measure : Measure E}
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure w_measure]
    (hw : ∀ g : E →ᵇ ℝ, Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂w_measure)))
    (hf : Continuous f) (h2 : ∀ i, MemLp f 2 (ν i)) (h_memlp : MemLp f 2 w_measure) {B : ℝ}
    (hB : ∀ i, ∫ z, f z ^ 2 ∂ν i ≤ B) : Tendsto (fun i => ∫ z, f z ∂ν i) atTop (𝓝 (∫ z, f z
        ∂w_measure)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set C := |B| + ∫ z, f z ^ 2 ∂w_measure + 1
  have h0 : 0 ≤ ∫ z, f z ^ 2 ∂w_measure := integral_nonneg fun z => sq_nonneg (f z)
  have hC : 0 < C := by linarith [abs_nonneg B]
  have hR : 0 < 3 * C / ε := by positivity
  have cone_element_from_finset : C / (3 * C / ε) = ε / 3 := by field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hw (bounded_continuous_clamp hf hR.le)) (ε / 3) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  have h1 := integral_truncation_error hf hR (ν i) (h2 i)
  have h3 := integral_truncation_error hf hR w_measure h_memlp
  have choice_2_aI1_n1_le_k0_2T : (∫ z, f z ^ 2 ∂ν i) / (3 * C / ε) ≤ ε / 3 :=
    cone_element_from_finset ▸ div_le_div_of_nonneg_right (by linarith [hB i, le_abs_self B]) hR.le
  have card_le_two_pow_T : (∫ z, f z ^ 2 ∂w_measure) / (3 * C / ε) ≤ ε / 3 :=
    cone_element_from_finset ▸ div_le_div_of_nonneg_right (by linarith [abs_nonneg B]) hR.le
  rw [abs_le] at h1 h3; have h4 := hN i hi; rw [Real.dist_eq, abs_lt] at h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

end section_name_19

end entropy_decomposition_determinant.gaussian_triangular_measure_convergence
