module
public import Proofs.empty_module_5

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries Complex Filter Topology

private theorem taylor_coeff_formula_valuation_height_bounds_5 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (artin_exponential_series f) = iteratedDeriv n f 0 / n.factorial := by
  simp [artin_exponential_series, coeff_mk]

private theorem taylor_series_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    artin_exponential_series (fun s ↦ f s + g s) = artin_exponential_series f + artin_exponential_series g := by
  ext n
  rw [map_add, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem taylor_series_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    artin_exponential_series (fun s ↦ f s - g s) = artin_exponential_series f - artin_exponential_series g := by
  ext n
  rw [map_sub, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem taylor_series_mul_valuation_height_bounds_5 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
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

private theorem taylor_series_const_valuation_height_bounds_5 (c : ℂ) : artin_exponential_series (fun _ ↦ c) = C c := by
  ext n
  rw [taylor_coeff_formula_valuation_height_bounds_5, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem taylor_series_id : artin_exponential_series (fun s ↦ s) = X := by
  ext n
  rw [taylor_coeff_formula_valuation_height_bounds_5, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem taylor_series_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    artin_exponential_series (fun s ↦ f s ^ n) = artin_exponential_series f ^ n := by
  induction n with
  | zero => simpa using taylor_series_const_valuation_height_bounds_5 1
  | succ n ih =>
    simp only [pow_succ]
    rw [taylor_series_mul_valuation_height_bounds_5 (by fun_prop) hf, ih]

private theorem taylor_series_of_derivative (f : ℂ → ℂ) :
    artin_exponential_series (deriv f) = d⁄dX (artin_exponential_series f) := by
  ext n
  rw [coeff_derivative, taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

private theorem taylor_series_zero_of_vanishing_near_zero {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    artin_exponential_series f = 0 := by
  ext n
  rw [taylor_coeff_formula_valuation_height_bounds_5, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem taylor_series_zero_implies_vanish {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : artin_exponential_series f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [taylor_coeff_formula_valuation_height_bounds_5, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

theorem j_invariant_derivative_taylor_condition {j₀ u : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = 0)
    (h1 : deriv ψ 0 = u) (h_basis_3 : ∀ᶠ s in 𝓝 0, monodromy_constraint_expression j₀ ψ s = 0) :
    modular_equation_condition j₀ u (artin_exponential_series ψ) := by
  have d1 : AnalyticAt ℂ (deriv ψ) 0 := hψ.deriv
  have d2 : AnalyticAt ℂ (deriv (deriv ψ)) 0 := d1.deriv
  have d3 : AnalyticAt ℂ (deriv (deriv (deriv ψ))) 0 := d2.deriv
  have hT : artin_exponential_series (monodromy_constraint_expression j₀ ψ) = 0 := taylor_series_zero_of_vanishing_near_zero h_basis_3
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, taylor_coeff_formula_valuation_height_bounds_5]
    simp [h0]
  · rw [taylor_coeff_formula_valuation_height_bounds_5]
    simp [h1]
  · intro x y hx hy
    subst hx hy
    rw [← sub_eq_zero, ← hT]
    symm
    change artin_exponential_series (fun s ↦ monodromy_constraint_expression j₀ ψ s) = _
    simp only [monodromy_constraint_expression]
    repeat (first | rw [taylor_series_sub] | rw [taylor_series_add] | rw [taylor_series_mul_valuation_height_bounds_5] |
      rw [taylor_series_pow] | rw [taylor_series_const_valuation_height_bounds_5] | rw [taylor_series_id] |
      rw [taylor_series_of_derivative])
    all_goals try fun_prop
    simp only [map_ofNat]

private theorem taylor_series_of_mv_poly_eval_shifted {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) 0 ∧
      artin_exponential_series (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) =
        MvPolynomial.aeval ![C j₀ + X, C j₀ + artin_exponential_series ψ] A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C]
    exact ⟨analyticAt_const, by rw [taylor_series_const_valuation_height_bounds_5]; rfl⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, by rw [taylor_series_add hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hx : artin_exponential_series (fun s ↦ j₀ + s) = C j₀ + X :=
        (taylor_series_add analyticAt_const analyticAt_id).trans
          (by rw [taylor_series_const_valuation_height_bounds_5]; exact congrArg (C j₀ + ·) taylor_series_id)
      rw [taylor_series_mul_valuation_height_bounds_5 hp.1 (by fun_prop), hp.2, hx]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hy : artin_exponential_series (fun s ↦ j₀ + ψ s) = C j₀ + artin_exponential_series ψ :=
        (taylor_series_add analyticAt_const hψ).trans (by rw [taylor_series_const_valuation_height_bounds_5])
      rw [taylor_series_mul_valuation_height_bounds_5 hp.1 (by fun_prop), hp.2, hy]

theorem vanishing_of_polynomial_from_taylor_series_zero {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    {A : MvPolynomial (Fin 2) ℂ}
    (h : MvPolynomial.aeval ![C j₀ + X, C j₀ + artin_exponential_series ψ] A = 0) :
    ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0 := by
  obtain ⟨ha, ht⟩ := taylor_series_of_mv_poly_eval_shifted (j₀ := j₀) hψ A
  exact taylor_series_zero_implies_vanish ha (ht.trans h)

end valuation_height_bounds_4
