module
public import Proofs.analytic_torsion_convergence

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries Filter Topology

private theorem taylor_coeff_formula_valuation_height_bounds_5 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (artin_exponential_series f) = iteratedDeriv n f 0 / n.factorial := by
  simp [artin_exponential_series, coeff_mk]

private theorem power_series_local_agreement {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    artin_exponential_series f = artin_exponential_series g := by
  ext n
  rw [taylor_coeff_formula_valuation_height_bounds_5, taylor_coeff_formula_valuation_height_bounds_5, h.iteratedDeriv_eq n]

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

private theorem taylor_series_zero_implies_vanish {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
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

private theorem taylor_series_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    artin_exponential_series (fun s ↦ f s ^ n) = artin_exponential_series f ^ n := by
  induction n with
  | zero => simpa using taylor_series_const_valuation_height_bounds_5 1
  | succ n ih =>
    simp only [pow_succ]
    rw [taylor_series_mul_valuation_height_bounds_5 (by fun_prop) hf, ih]

private theorem taylor_series_id : artin_exponential_series (fun s ↦ s) = X := by
  ext n
  rw [taylor_coeff_formula_valuation_height_bounds_5, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp


private theorem taylor_series_polynomial_composition {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0)
    (Q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ Q.eval (u t)) 0 ∧
      artin_exponential_series (fun t ↦ Q.eval (u t)) = Polynomial.aeval (artin_exponential_series u) Q := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [Polynomial.eval_add, map_add]
    exact ⟨hP.1.add hQ.1, by rw [taylor_series_add hP.1 hQ.1, hP.2, hQ.2]⟩
  | monomial k a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial, PowerSeries.algebraMap_eq]
    have hk : AnalyticAt ℂ (fun t ↦ u t ^ k) 0 := hu.pow k
    refine ⟨analyticAt_const.mul hk, ?_⟩
    rw [taylor_series_mul_valuation_height_bounds_5 (f := fun _ ↦ a) analyticAt_const hk, taylor_series_const_valuation_height_bounds_5,
      taylor_series_pow hu]

private theorem aeval_X_coeff (P : Polynomial ℂ) (n : ℕ) :
    coeff n (Polynomial.aeval (X : ℂ⟦X⟧) P) = P.coeff n := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Polynomial.coeff_monomial, PowerSeries.algebraMap_eq,
      coeff_C_mul_X_pow]
    split_ifs <;> simp_all

private theorem analytic_factorization_valuation_height_bounds_5 {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (μ : ℕ) :
    ∃ (P : Polynomial ℂ) (h : ℂ → ℂ), (∀ n, μ ≤ n → P.coeff n = 0) ∧ AnalyticAt ℂ h 0 ∧
      ∀ w, ψ w = P.eval w + w ^ μ * h w := by
  induction μ with
  | zero => exact ⟨0, ψ, fun n _ ↦ by simp, hψ, fun w ↦ by simp⟩
  | succ μ ih =>
    obtain ⟨P, h, hP, hh, h_psi_inclusion⟩ := ih
    obtain ⟨q, hq⟩ := hh
    refine ⟨P + Polynomial.C (h 0) * Polynomial.X ^ μ, dslope h 0, fun n hn ↦ ?_,
      ⟨_, hq.has_fpower_series_dslope_fslope⟩, fun w ↦ ?_⟩
    · rw [Polynomial.coeff_add, hP n (by omega), Polynomial.coeff_C_mul_X_pow]
      simp [show n ≠ μ by omega]
    · have hd := sub_smul_dslope h 0 w
      rw [sub_zero, smul_eq_mul] at hd
      rw [h_psi_inclusion w, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, pow_succ]
      linear_combination (-(w ^ μ)) * hd

private theorem constant_coefficient_of_aeval {U : ℂ⟦X⟧} (hU : constantCoeff U = 0) (Q : Polynomial ℂ) :
    constantCoeff (Polynomial.aeval U Q) = Q.coeff 0 := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow, hU, Polynomial.coeff_monomial,
      PowerSeries.algebraMap_eq, constantCoeff_C]
    rcases k with _ | k <;> simp

private theorem aeval_divisibility_implies_zero {U : ℂ⟦X⟧} (hU : U ≠ 0) (h_bound_31 : constantCoeff U = 0)
    {D : Polynomial ℂ} {μ : ℕ} (hD : ∀ n, μ ≤ n → D.coeff n = 0)
    (hdvd : U ^ μ ∣ Polynomial.aeval U D) : D = 0 := by
  by_contra kernel_nonzero
  set k := D.natTrailingDegree
  have hk : D.coeff k ≠ 0 := by
    rw [← Polynomial.trailingCoeff]
    exact mt Polynomial.trailingCoeff_eq_zero.mp kernel_nonzero
  have h_eq_mu : k < μ := by
    by_contra h
    exact hk (hD k (by omega))
  obtain ⟨D', hD'⟩ : Polynomial.X ^ k ∣ D := Polynomial.X_pow_dvd_iff.mpr fun d hd ↦
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h0 : D'.coeff 0 ≠ 0 := by
    have := Polynomial.coeff_X_pow_mul D' k 0
    rw [zero_add, ← hD'] at this
    rwa [← this]
  obtain ⟨w, hw⟩ := hdvd
  rw [hD', map_mul, map_pow, Polynomial.aeval_X,
    show μ = k + (μ - k) by omega, pow_add, mul_assoc] at hw
  have hw' := mul_left_cancel₀ (pow_ne_zero k hU) hw
  have := congrArg constantCoeff hw'
  rw [constant_coefficient_of_aeval h_bound_31, map_mul, map_pow, h_bound_31, zero_pow (by omega), zero_mul] at this
  exact h0 this

theorem implies_analytic_factorization_property : analytic_factorization_property_valuation_height_bounds_5 := by
  intro j₀ F G ψ φ hF hG hψ h_min_spec gz_nonzero term_slecgy hφ
  set u : ℂ → ℂ := fun t ↦ G t - j₀ with h_u_exists_2
  have hu : AnalyticAt ℂ u 0 := hG.sub analyticAt_const
  have hU : artin_exponential_series u = artin_exponential_series G - C j₀ := by
    rw [h_u_exists_2, taylor_series_sub hG analyticAt_const, taylor_series_const_valuation_height_bounds_5]
  have h_bound_31 : constantCoeff (artin_exponential_series u) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, taylor_coeff_formula_valuation_height_bounds_5]
    simp [h_u_exists_2, h_min_spec]
  have hUne : artin_exponential_series u ≠ 0 := by
    intro h
    have hz := taylor_series_zero_implies_vanish hu h
    obtain ⟨t, ht, ht'⟩ := ((hz.filter_mono nhdsWithin_le_nhds).and gz_nonzero).exists
    exact ht' (sub_eq_zero.mp ht)
  have hu0 : u 0 = 0 := by simp [h_u_exists_2, h_min_spec]
  have key : ∀ μ, trunc μ (artin_exponential_series ψ) = trunc μ φ := by
    intro μ
    obtain ⟨P, h, hP, hh, h_psi_inclusion⟩ := analytic_factorization_valuation_height_bounds_5 hψ μ
    have log_height_bound_3 : AnalyticAt ℂ (fun t ↦ h (u t)) 0 := by
      rw [← hu0] at hh
      exact hh.comp hu
    have surj_witness := taylor_series_polynomial_composition hu P
    have h_fixed := taylor_series_polynomial_composition (u := fun s ↦ s) analyticAt_id P
    have h_taylor_composition := taylor_series_polynomial_composition (u := fun s ↦ s) analyticAt_id
      (Polynomial.X ^ μ)
    simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
      taylor_series_id] at h_taylor_composition
    rw [taylor_series_id] at h_fixed
    have power_in_span : AnalyticAt ℂ (fun t ↦ u t ^ μ) 0 := hu.pow μ
    have h_diag_approx : trunc μ (artin_exponential_series ψ) = P := by
      have hs : artin_exponential_series ψ = Polynomial.aeval (X : ℂ⟦X⟧) P + X ^ μ * artin_exponential_series h := by
        have h_sum_elim_eq : ψ = fun w ↦ P.eval w + w ^ μ * h w := funext h_psi_inclusion
        rw [h_sum_elim_eq, taylor_series_add (f := fun w ↦ P.eval w) (g := fun w ↦ w ^ μ * h w) h_fixed.1
          (h_taylor_composition.1.mul hh), taylor_series_mul_valuation_height_bounds_5 (f := fun w ↦ w ^ μ) h_taylor_composition.1 hh, h_fixed.2,
          h_taylor_composition.2]
      ext n
      rw [coeff_trunc, hs]
      split_ifs with hn
      · rw [map_add, aeval_X_coeff, coeff_X_pow_mul']
        simp [show ¬ μ ≤ n by omega]
      · exact (hP n (by omega)).symm
    have hcomp : artin_exponential_series F - C j₀ - Polynomial.aeval (artin_exponential_series u) P =
        artin_exponential_series u ^ μ * artin_exponential_series (fun t ↦ h (u t)) := by
      have homogeneous_form_eval_diophantine_approximation_main_2 : F =ᶠ[𝓝 0] fun t ↦ j₀ + (P.eval (u t) + u t ^ μ * h (u t)) := by
        filter_upwards [term_slecgy] with t ht
        rw [ht, h_psi_inclusion]
      have h_submodule_pow_le := taylor_series_polynomial_composition hu (Polynomial.X ^ μ)
      simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X] at h_submodule_pow_le
      rw [power_series_local_agreement homogeneous_form_eval_diophantine_approximation_main_2,
        taylor_series_add (f := fun _ ↦ j₀) (g := fun t ↦ P.eval (u t) + u t ^ μ * h (u t))
          analyticAt_const (surj_witness.1.add (power_in_span.mul log_height_bound_3)),
        taylor_series_add (f := fun t ↦ P.eval (u t)) (g := fun t ↦ u t ^ μ * h (u t)) surj_witness.1
          (power_in_span.mul log_height_bound_3),
        taylor_series_mul_valuation_height_bounds_5 (f := fun t ↦ u t ^ μ) power_in_span log_height_bound_3, taylor_series_const_valuation_height_bounds_5,
        surj_witness.2, h_submodule_pow_le.2]
      ring
    obtain ⟨g, hg⟩ := hφ μ
    rw [← hU] at hg
    have hD : artin_exponential_series u ^ μ ∣
        Polynomial.aeval (artin_exponential_series u) (trunc μ (artin_exponential_series ψ) - trunc μ φ) := by
      refine ⟨g - artin_exponential_series (fun t ↦ h (u t)), ?_⟩
      rw [h_diag_approx, map_sub, mul_sub, ← hg, ← hcomp]
      ring
    have hz := aeval_divisibility_implies_zero hUne h_bound_31 (D := trunc μ (artin_exponential_series ψ) - trunc μ φ)
      (μ := μ) (fun n hn ↦ by
        rw [Polynomial.coeff_sub, coeff_trunc, coeff_trunc]
        simp [show ¬ n < μ by omega]) hD
    exact sub_eq_zero.mp hz
  ext n
  have hn := congrArg (fun P : Polynomial ℂ ↦ P.coeff n) (key (n + 1))
  simp only [coeff_trunc, Nat.lt_add_one, ↓reduceIte] at hn
  exact hn.symm

end valuation_height_bounds_4
