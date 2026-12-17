import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik


namespace invariant_function_structure
namespace Core
namespace gamma_log_derivative

open Complex Filter Topology MeasureTheory

private lemma power_inequality_between_exponents (x a c σ : ℝ) (hx : 0 < x) (ha : a ≤ σ) (hc : σ ≤ c) :
    x ^ (σ - 1) ≤ x ^ (a - 1) + x ^ (c - 1) := by
  have h1 : 0 ≤ x ^ (a - 1) := Real.rpow_nonneg hx.le _
  have h2 : 0 ≤ x ^ (c - 1) := Real.rpow_nonneg hx.le _
  rcases le_or_gt x 1 with hx1 | hx1
  · have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show a - 1 ≤ σ - 1 by linarith)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le hx1.le (show σ - 1 ≤ c - 1 by linarith)
    linarith

private noncomputable def truncated_approx_to_exp (n : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioc 0 (n : ℝ)) (fun x : ℝ => (1 - x / n) ^ n) x

private lemma truncated_approx_measurable (n : ℕ) : Measurable (truncated_approx_to_exp n) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

private lemma truncated_approx_bounds (n : ℕ) (x : ℝ) :
    0 ≤ truncated_approx_to_exp n x ∧ truncated_approx_to_exp n x ≤ Real.exp (-x) := by
  unfold truncated_approx_to_exp
  by_cases h : x ∈ Set.Ioc 0 (n : ℝ)
  · rw [Set.indicator_of_mem h]
    have hn : (0 : ℝ) < n := lt_of_lt_of_le h.1 h.2
    refine ⟨pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h.2 hn.le)) _, ?_⟩
    exact Real.one_sub_div_pow_le_exp_neg h.2
  · rw [Set.indicator_of_notMem h]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

private lemma truncated_approx_converges_to_exp (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => truncated_approx_to_exp n x) atTop (𝓝 (Real.exp (-x))) := by
  apply Tendsto.congr'
  · change ∀ᶠ n : ℕ in atTop, (1 - x / n) ^ n = truncated_approx_to_exp n x
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    rw [Nat.ceil_le] at hn
    unfold truncated_approx_to_exp
    rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 (n : ℝ) from ⟨hx, hn⟩)]
  · convert Real.tendsto_one_add_div_pow_exp (-x) using 1
    ext1 n
    rw [neg_div, ← sub_eq_add_neg]

private noncomputable def gamma_approx_error_integral (a c : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), |truncated_approx_to_exp n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1))

private lemma exp_weighted_integrable (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * (x ^ (a - 1) + x ^ (c - 1))) (Set.Ioi 0) := by
  have := (Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hc)
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  ring

private lemma error_weighted_integrable (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun x : ℝ => |truncated_approx_to_exp n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1)))
      (Set.Ioi 0) := by
  refine Integrable.mono' (exp_weighted_integrable a c ha hc) ?_ ?_
  · exact ((((truncated_approx_measurable n).sub (by fun_prop)).abs).mul (by fun_prop)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    obtain ⟨h0, h1⟩ := truncated_approx_bounds n x
    have hw : 0 ≤ x ^ (a - 1) + x ^ (c - 1) :=
      add_nonneg (Real.rpow_nonneg hx'.le _) (Real.rpow_nonneg hx'.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_abs]
    gcongr
    rw [abs_le]
    constructor <;> linarith

private lemma error_integral_tendsto_zero (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (gamma_approx_error_integral a c) atTop (𝓝 0) := by
  have key := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun n x => |truncated_approx_to_exp n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1)))
    (f := fun _ => (0 : ℝ))
    (fun x => Real.exp (-x) * (x ^ (a - 1) + x ^ (c - 1)))
    (fun n => (error_weighted_integrable a c ha hc n).1) (exp_weighted_integrable a c ha hc) ?_ ?_
  · show Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ),
        |truncated_approx_to_exp n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1))) atTop (𝓝 0)
    simpa using key
  · intro n
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    obtain ⟨h0, h1⟩ := truncated_approx_bounds n x
    have hw : 0 ≤ x ^ (a - 1) + x ^ (c - 1) :=
      add_nonneg (Real.rpow_nonneg hx'.le _) (Real.rpow_nonneg hx'.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_abs]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    have h := ((truncated_approx_converges_to_exp x hx').sub_const (Real.exp (-x))).abs.mul_const
      (x ^ (a - 1) + x ^ (c - 1))
    simpa using h

private lemma gamma_seq_integral_representation (s : ℂ) (hs : 0 < s.re) (n : ℕ) (hn : n ≠ 0) :
    GammaSeq s n = ∫ x in Set.Ioi (0 : ℝ), ((truncated_approx_to_exp n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [GammaSeq_eq_approx_Gamma_integral hs hn,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n)]
  have hI := MeasureTheory.integral_indicator (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun x : ℝ => ((1 - x / n) ^ n : ℝ) * (x : ℂ) ^ (s - 1))
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) n))
  rw [Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self] at hI
  rw [← hI]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold truncated_approx_to_exp
  by_cases h : x ∈ Set.Ioc 0 (n : ℝ)
  · simp only [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

private lemma gamma_approx_error_bound (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (s : ℂ)
    (hsa : a ≤ s.re) (eval2_homogeneous_scaling_compatible_embedding_lifting : s.re ≤ c) (n : ℕ) (hn : n ≠ 0) :
    ‖Gamma s - GammaSeq s n‖ ≤ gamma_approx_error_integral a c n := by
  have hs : 0 < s.re := lt_of_lt_of_le ha hsa
  have hG : IntegrableOn (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))
      (Set.Ioi 0) := Complex.GammaIntegral_convergent hs
  have hcp : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Complex.measurable_ofReal.pow_const _).aestronglyMeasurable
  have hT : IntegrableOn (fun x : ℝ => ((truncated_approx_to_exp n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))
      (Set.Ioi 0) := by
    refine Integrable.mono' (Real.GammaIntegral_convergent hs) ?_ ?_
    · exact ((Complex.measurable_ofReal.comp (truncated_approx_measurable n)).aestronglyMeasurable).mul hcp
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have hx' : (0 : ℝ) < x := hx
      obtain ⟨h0, h1⟩ := truncated_approx_bounds n x
      rw [norm_mul, Complex.norm_of_nonneg h0, norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re]
      gcongr
  rw [Gamma_eq_integral hs, GammaIntegral, gamma_seq_integral_representation s hs n hn,
    ← integral_sub hG hT]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
    (error_weighted_integrable a c ha hc n) ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hx' : (0 : ℝ) < x := hx
  have e : ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) - ((truncated_approx_to_exp n x : ℝ) : ℂ) *
      (x : ℂ) ^ (s - 1) = ((Real.exp (-x) - truncated_approx_to_exp n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
    push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re]
  gcongr
  exact power_inequality_between_exponents x a c s.re hx' hsa eval2_homogeneous_scaling_compatible_embedding_lifting

theorem gamma_seq_uniform_convergence (a b : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun n : ℕ => fun s : ℂ => GammaSeq s n) Gamma atTop
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
  have hc : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hE := (error_integral_tendsto_zero a (max a b) ha hc).eventually (gt_mem_nhds hε)
  filter_upwards [hE, eventually_ne_atTop 0] with n hn quadratic_form_real_part_nonnegativity s hs
  rw [dist_eq_norm]
  exact lt_of_le_of_lt
    (gamma_approx_error_bound a (max a b) ha hc s hs.1 (hs.2.trans (le_max_right a b)) n quadratic_form_real_part_nonnegativity) hn

end gamma_log_derivative
end Core
end invariant_function_structure
