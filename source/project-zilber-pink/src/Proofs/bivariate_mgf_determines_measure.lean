module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant

theorem tail_measure_continuity (μ : Measure ℝ) [IsFiniteMeasure μ] {t c : ℝ}
    (h : ∀ c' < c, t ≤ μ.real (Ici c')) : t ≤ μ.real (Ici c) := by
  have hs : ⋂ r > OrderDual.toDual c, Ici (OrderDual.ofDual r) = Ici c := by
    ext x
    simp [OrderDual.forall, forall_lt_imp_le_iff_le_of_dense]
  have := tendsto_measure_biInter_gt (μ := μ) (s := fun r : ℝᵒᵈ => Ici (OrderDual.ofDual r))
    (a := OrderDual.toDual c) (fun _ _ => measurableSet_Ici.nullMeasurableSet)
    (fun _ _ _ hij => Ici_subset_Ici.2 hij)
    ⟨OrderDual.toDual (c - 1), show c - 1 < c by linarith, measure_ne_top _ _⟩
  rw [hs] at this
  exact ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top μ _)).comp this)
    (eventually_nhdsWithin_of_forall fun r hr => h _ hr)

theorem measure_equality_from_tail_bounds {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ c c', c < c' → μ.real (Ici c') ≤ ν.real (Ici c))
    (h' : ∀ c c', c < c' → ν.real (Ici c') ≤ μ.real (Ici c)) : μ = ν := by
  refine Measure.ext_of_Ici μ ν fun c => (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (measure_ne_top _ _)).1 (le_antisymm ?_ ?_)
  exacts [tail_measure_continuity ν fun c' hc' => h c' c hc',
    tail_measure_continuity μ fun c' hc' => h' c' c hc']

theorem mgf_determines_distribution {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsFiniteMeasure μ'] {X : Ω → ℝ} {Y : Ω' → ℝ} (hX : Measurable X)
    (hY : Measurable Y)
    (int : ∀ t, Integrable (fun ω => Real.exp (t * X ω)) μ) (h : mgf X μ = mgf Y μ') :
    μ.map X = μ'.map Y := by
  exact Measure.ext_of_complexMGF_eq hX.aemeasurable hY.aemeasurable
    (funext fun _ => eqOn_complexMGF_of_mgf h (by simp [integrableExpSet, int]))

def bivariate_mgf (ν : Measure (ℝ × ℝ)) (s t : ℝ) : ℝ := ∫ p, Real.exp (s * p.1 + t * p.2) ∂ν

def bivariate_mgf_integrable (ν : Measure (ℝ × ℝ)) : Prop :=
  ∀ s t : ℝ, Integrable (fun p : ℝ × ℝ => Real.exp (s * p.1 + t * p.2)) ν

theorem bivariate_mgf_from_marginals {ν : Measure (ℝ × ℝ)}
    (h₁ : ∀ s, Integrable (fun p : ℝ × ℝ => Real.exp (s * p.1)) ν)
    (h₂ : ∀ t, Integrable (fun p : ℝ × ℝ => Real.exp (t * p.2)) ν) : bivariate_mgf_integrable ν := by
  intro s t
  refine ((h₁ (2 * s)).add (h₂ (2 * t))).mono' (by fun_prop) (ae_of_all _ fun p => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply, two_mul, add_mul, Real.exp_add, abs_mul, Real.abs_exp]
  nlinarith [sq_nonneg (Real.exp (s * p.1) - Real.exp (t * p.2)),
    mul_pos (Real.exp_pos (s * p.1)) (Real.exp_pos (t * p.2))]

theorem bivariate_mgf_integrable.bivariate_mgf_analytic_entropy_decomposition_determinant_3 {ν : Measure (ℝ × ℝ)} (h : bivariate_mgf_integrable ν) (u v : ℝ) :
    AnalyticOnNhd ℝ (fun τ => bivariate_mgf ν (1 + τ * u) (1 + τ * v)) univ := by
  set f : ℝ × ℝ → ℝ := fun p => p.1 + p.2
  set X : ℝ × ℝ → ℝ := fun p => u * p.1 + v * p.2
  have hf : Integrable (fun p => Real.exp (f p)) ν := by simpa [f] using h 1 1
  rcases eq_zero_or_neZero ν with rfl | hν
  · simpa [bivariate_mgf] using analyticOnNhd_const
  have h_set_eq_singleton : integrableExpSet X (ν.tilted f) = univ := eq_univ_of_forall fun τ =>
    (integrable_tilted_iff hf _).2 ((h (1 + τ * u) (1 + τ * v)).congr (ae_of_all _ fun p => by
      simp only [smul_eq_mul, f, X, ← Real.exp_add]
      ring_nf))
  convert ((analyticOnNhd_const (v := ∫ p, Real.exp (f p) ∂ν)).mul
    (analyticOnNhd_mgf (X := X) (μ := ν.tilted f))).mono (by simp [h_set_eq_singleton]) with τ
  rw [mgf, integral_tilted, ← integral_const_mul, bivariate_mgf]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [smul_eq_mul]
  rw [div_mul_eq_mul_div, mul_div_assoc', mul_div_cancel_left₀ _ (integral_exp_pos hf).ne',
    ← Real.exp_add]
  simp only [f, X]
  ring_nf

theorem bivariate_mgf_agreement_everywhere {ν γ : Measure (ℝ × ℝ)} (hν : bivariate_mgf_integrable ν) (hγ : bivariate_mgf_integrable γ)
    (h : ∀ s > 0, ∀ t > 0, bivariate_mgf ν s t = bivariate_mgf γ s t) (s t : ℝ) : bivariate_mgf ν s t = bivariate_mgf γ s t := by
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ w : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * w := fun w =>
    ((by fun_prop : Continuous fun τ : ℝ => 1 + τ * w).tendsto 0).eventually (lt_mem_nhds (by simp))
  have heq := (hν.bivariate_mgf_analytic_entropy_decomposition_determinant_3 (s - 1) (t - 1)).eqOn_of_preconnected_of_eventuallyEq
    (hγ.bivariate_mgf_analytic_entropy_decomposition_determinant_3 (s - 1) (t - 1)) isPreconnected_univ (mem_univ 0)
    (by filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2 (s - 1), homogeneous_form_eval_diophantine_approximation_main_2 (t - 1)] with τ h₁ h₂ using h _ h₁ _ h₂) (mem_univ 1)
  simpa using heq

theorem bivariate_measure_uniqueness_from_mgf {ν γ : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] [IsFiniteMeasure γ]
    (hν : bivariate_mgf_integrable ν)
    (hγ : bivariate_mgf_integrable γ) (h : ∀ s > 0, ∀ t > 0, bivariate_mgf ν s t = bivariate_mgf γ s t) : ν = γ := by
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  have exp_nilpotent_intertiner : ∀ (τ : ℝ) (p : ℝ × ℝ), Real.exp (τ * L p)
      = Real.exp (τ * L (1, 0) * p.1 + τ * L (0, 1) * p.2) := fun τ p => by
    nth_rw 1 [show p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp]
    simp only [map_add, map_smul, smul_eq_mul]
    ring_nf
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one,
    mgf_determines_distribution L.continuous.measurable L.continuous.measurable
      (fun τ => (hν _ _).congr (ae_of_all _ fun p => (exp_nilpotent_intertiner τ p).symm))
      (funext fun τ => by simp only [mgf, exp_nilpotent_intertiner]; exact bivariate_mgf_agreement_everywhere hν hγ h _ _)]

def gaussian_triangular_measure (p q s : ℝ) : Measure (ℝ × ℝ) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun z => (p * z.1, q * z.1 + s * z.2)

instance (p q s : ℝ) : IsProbabilityMeasure (gaussian_triangular_measure p q s) :=
  by rw [gaussian_triangular_measure]; infer_instance

theorem gaussian_mgf_formula (t : ℝ) :
    ∫ z, Real.exp (t * z) ∂gaussianReal 0 1 = Real.exp (t ^ 2 / 2) := by
  simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t

private theorem polynomial_equality_lemma (p q s a b : ℝ) (z : ℝ × ℝ) :
    Real.exp (a * (p * z.1) + b * (q * z.1 + s * z.2)) =
      Real.exp ((a * p + b * q) * z.1) * Real.exp (b * s * z.2) := by
  rw [← Real.exp_add]; ring_nf

theorem gaussian_bivariate_mgf_integrable (p q s : ℝ) : bivariate_mgf_integrable (gaussian_triangular_measure p q s) := by
  intro a b
  rw [gaussian_triangular_measure, integrable_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, polynomial_equality_lemma]
  exact (integrable_exp_mul_gaussianReal _).mul_prod (integrable_exp_mul_gaussianReal _)

theorem gaussian_bivariate_mgf_formula (p q s a b : ℝ) :
    bivariate_mgf (gaussian_triangular_measure p q s) a b = Real.exp (((a * p + b * q) ^ 2 + (b * s) ^ 2) / 2) := by
  rw [bivariate_mgf, gaussian_triangular_measure, integral_map (by fun_prop) (by fun_prop)]
  simp only [polynomial_equality_lemma]
  rw [integral_prod_mul (fun x => Real.exp ((a * p + b * q) * x))
    (fun y => Real.exp (b * s * y)), gaussian_mgf_formula, gaussian_mgf_formula,
    ← Real.exp_add]
  ring_nf

end entropy_decomposition_determinant
