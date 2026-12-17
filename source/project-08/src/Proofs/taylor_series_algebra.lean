module
public import Proofs.j_invariant_algebraic_independence

@[expose] public section

namespace valuation_height_bounds_4

namespace taylor_series_algebra

open PowerSeries Filter Topology

theorem taylor_coeff_formula_valuation_height_bounds_5 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (artin_exponential_series f) = iteratedDeriv n f 0 / n.factorial := by
  simp [artin_exponential_series, coeff_mk]

theorem constant_coeff_equals_f_zero (f : ℂ → ℂ) :
    constantCoeff (artin_exponential_series f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, taylor_coeff_formula_valuation_height_bounds_5]
  simp

theorem power_series_local_agreement {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    artin_exponential_series f = artin_exponential_series g := by
  ext n
  rw [taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5, h.iteratedDeriv_eq n]

theorem taylor_series_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    artin_exponential_series (fun s ↦ f s + g s) = artin_exponential_series f + artin_exponential_series g := by
  ext n
  rw [map_add, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem taylor_series_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    artin_exponential_series (fun s ↦ f s - g s) = artin_exponential_series f - artin_exponential_series g := by
  ext n
  rw [map_sub, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem taylor_series_mul_valuation_height_bounds_5 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    artin_exponential_series (fun s ↦ f s * g s) = artin_exponential_series f * artin_exponential_series g := by
  ext n
  rw [taylor_coeff_formula_valuation_height_bounds_5, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

theorem taylor_series_const_valuation_height_bounds_5 (c : ℂ) : artin_exponential_series (fun _ ↦ c) = C c := by
  ext n
  rw [taylor_coeff_formula_valuation_height_bounds_5, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem taylor_series_id : artin_exponential_series (fun s ↦ s) = X := by
  ext n
  rw [taylor_coeff_formula_valuation_height_bounds_5, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

theorem taylor_series_zero_implies_vanish {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : artin_exponential_series f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [taylor_coeff_formula_valuation_height_bounds_5, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

def analytic_at_zero_subring_taylor_series_algebra : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' ha hb := AnalyticAt.mul ha hb
  one_mem' := analyticAt_const
  add_mem' ha hb := AnalyticAt.add ha hb
  zero_mem' := analyticAt_const
  neg_mem' ha := AnalyticAt.neg ha

theorem analytic_at_zero_subring_coe (f : analytic_at_zero_subring_taylor_series_algebra) : AnalyticAt ℂ (f : ℂ → ℂ) 0 := f.2

noncomputable def analytic_to_laurent_series_ring_hom : analytic_at_zero_subring_taylor_series_algebra →+* LaurentSeries ℂ where
  toFun f := HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series f)
  map_one' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series fun _ ↦ (1 : ℂ)) = 1
    rw [taylor_series_const_valuation_height_bounds_5, map_one, map_one]
  map_mul' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series fun s ↦ f.1 s * g.1 s) = _
    rw [taylor_series_mul_valuation_height_bounds_5 f.2 g.2, map_mul]
  map_zero' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series fun _ ↦ (0 : ℂ)) = 0
    rw [taylor_series_const_valuation_height_bounds_5, map_zero, map_zero]
  map_add' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series fun s ↦ f.1 s + g.1 s) = _
    rw [taylor_series_add f.2 g.2, map_add]

def analytic_eval_ring_hom_taylor_series_algebra (t : ℂ) : analytic_at_zero_subring_taylor_series_algebra →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) t).comp analytic_at_zero_subring_taylor_series_algebra.subtype

theorem analytic_eval_apply (t : ℂ) (f : analytic_at_zero_subring_taylor_series_algebra) : analytic_eval_ring_hom_taylor_series_algebra t f = (f : ℂ → ℂ) t := rfl

theorem laurent_series_injective_on_agreement {f g : analytic_at_zero_subring_taylor_series_algebra}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), analytic_eval_ring_hom_taylor_series_algebra t f = analytic_eval_ring_hom_taylor_series_algebra t g) :
    analytic_to_laurent_series_ring_hom f = analytic_to_laurent_series_ring_hom g :=
  congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (power_series_local_agreement h)

theorem laurent_series_zero_implies_vanish {f : analytic_at_zero_subring_taylor_series_algebra} (h : analytic_to_laurent_series_ring_hom f = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), analytic_eval_ring_hom_taylor_series_algebra t f = 0 := by
  have h' : artin_exponential_series (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h
  exact taylor_series_zero_implies_vanish f.2 h'

theorem nonzero_at_zero_implies_nonzero_laurent {f : analytic_at_zero_subring_taylor_series_algebra} (h : analytic_eval_ring_hom_taylor_series_algebra 0 f ≠ 0) : analytic_to_laurent_series_ring_hom f ≠ 0 := by
  intro h0
  have h' : artin_exponential_series (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h0
  apply h
  rw [analytic_eval_apply, ← constant_coeff_equals_f_zero (f : ℂ → ℂ), h', map_zero]

noncomputable def analytic_inv_taylor_series_algebra (f : analytic_at_zero_subring_taylor_series_algebra) (h : analytic_eval_ring_hom_taylor_series_algebra 0 f ≠ 0) : analytic_at_zero_subring_taylor_series_algebra :=
  ⟨fun t ↦ ((f : ℂ → ℂ) t)⁻¹, AnalyticAt.inv f.2 h⟩

theorem analytic_inv_eval (f : analytic_at_zero_subring_taylor_series_algebra) (h : analytic_eval_ring_hom_taylor_series_algebra 0 f ≠ 0) (t : ℂ) :
    analytic_eval_ring_hom_taylor_series_algebra t (analytic_inv_taylor_series_algebra f h) = (analytic_eval_ring_hom_taylor_series_algebra t f)⁻¹ := rfl

theorem analytic_inv_laurent_series (f : analytic_at_zero_subring_taylor_series_algebra) (h : analytic_eval_ring_hom_taylor_series_algebra 0 f ≠ 0) :
    analytic_to_laurent_series_ring_hom (analytic_inv_taylor_series_algebra f h) = (analytic_to_laurent_series_ring_hom f)⁻¹ := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℂ), analytic_eval_ring_hom_taylor_series_algebra t f ≠ 0 :=
    (analytic_at_zero_subring_coe f).continuousAt.eventually_ne h
  have h1 : analytic_to_laurent_series_ring_hom (analytic_inv_taylor_series_algebra f h * f) = analytic_to_laurent_series_ring_hom 1 := laurent_series_injective_on_agreement (by
    filter_upwards [hc] with t ht
    rw [map_mul, analytic_inv_eval, map_one, inv_mul_cancel₀ ht])
  rw [map_mul, map_one] at h1
  exact eq_inv_of_mul_eq_one_left h1

def analytic_id : analytic_at_zero_subring_taylor_series_algebra := ⟨fun t ↦ t, analyticAt_id⟩

theorem hahn_series_single_one_eq : analytic_to_laurent_series_ring_hom analytic_id = HahnSeries.single 1 1 := by
  change HahnSeries.ofPowerSeries ℤ ℂ (artin_exponential_series fun t ↦ t) = _
  rw [taylor_series_id, HahnSeries.ofPowerSeries_X]

end taylor_series_algebra

end valuation_height_bounds_4
