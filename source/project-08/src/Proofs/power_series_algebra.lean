module
public import Proofs.analytic_torsion_convergence
public import Proofs.hensel_lemma
public import Proofs.weierstrass_division_polynomial
public import Proofs.weierstrass_sequence_condition
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.LaurentSeries

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries Filter Topology

private theorem taylor_coefficient_formula_valuation_height_bounds_5 (f : ℂ → ℂ) (n : ℕ) :
    coeff n (artin_exponential_series f) = iteratedDeriv n f 0 / n.factorial := by
  simp [artin_exponential_series, coeff_mk]

private theorem constant_coeff_equals_f_zero (f : ℂ → ℂ) :
    constantCoeff (artin_exponential_series f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, taylor_coefficient_formula_valuation_height_bounds_5]
  simp

private theorem power_series_additive_valuation_height_bounds_5 {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    artin_exponential_series (fun s ↦ f s + g s) = artin_exponential_series f + artin_exponential_series g := by
  ext n
  rw [map_add, taylor_coefficient_formula_valuation_height_bounds_5, taylor_coefficient_formula_valuation_height_bounds_5, taylor_coefficient_formula_valuation_height_bounds_5,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem power_series_multiplicative {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    artin_exponential_series (fun s ↦ f s * g s) = artin_exponential_series f * artin_exponential_series g := by
  ext n
  rw [taylor_coefficient_formula_valuation_height_bounds_5, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [taylor_coefficient_formula_valuation_height_bounds_5, taylor_coefficient_formula_valuation_height_bounds_5]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem power_series_of_constant (c : ℂ) : artin_exponential_series (fun _ ↦ c) = C c := by
  ext n
  rw [taylor_coefficient_formula_valuation_height_bounds_5, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem power_series_of_identity : artin_exponential_series (fun s ↦ s) = X := by
  ext n
  rw [taylor_coefficient_formula_valuation_height_bounds_5, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem power_series_of_power {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    artin_exponential_series (fun s ↦ f s ^ n) = artin_exponential_series f ^ n := by
  induction n with
  | zero => simpa using power_series_of_constant 1
  | succ n ih =>
    simp only [pow_succ]
    rw [power_series_multiplicative (by fun_prop) hf, ih]

private theorem power_series_of_vanishing_function {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    artin_exponential_series f = 0 := by
  ext n
  rw [taylor_coefficient_formula_valuation_height_bounds_5, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem power_series_of_polynomial_eval (q : Polynomial ℂ) :
    AnalyticAt ℂ (fun t ↦ q.eval t) 0 ∧ artin_exponential_series (fun t ↦ q.eval t) = (q : ℂ⟦X⟧) := by
  induction q using Polynomial.induction_on with
  | C a => simpa using ⟨analyticAt_const, power_series_of_constant a⟩
  | add q r hq hr =>
    simp only [Polynomial.eval_add, Polynomial.coe_add]
    exact ⟨hq.1.add hr.1, by rw [power_series_additive_valuation_height_bounds_5 hq.1 hr.1, hq.2, hr.2]⟩
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    refine ⟨by fun_prop, ?_⟩
    have hp := power_series_of_power (f := fun s : ℂ ↦ s) analyticAt_id (n + 1)
    rw [power_series_multiplicative analyticAt_const (by fun_prop), power_series_of_constant, hp,
      power_series_of_identity]

private theorem power_series_of_polynomial_composition (Q : Polynomial (Polynomial ℂ)) {g : ℂ → ℂ}
    (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun t ↦ Q.evalEval t (g t)) 0 ∧
      artin_exponential_series (fun t ↦ Q.evalEval t (g t)) = Polynomial.aeval (artin_exponential_series g) Q := by
  induction Q using Polynomial.induction_on with
  | C q =>
    simp only [Polynomial.evalEval_C, Polynomial.aeval_C]
    exact (power_series_of_polynomial_eval q).imp id fun h ↦ h.trans (by simp [algebraMap_apply'])
  | add Q R hQ hR =>
    simp only [Polynomial.evalEval_add, map_add]
    exact ⟨hQ.1.add hR.1, by rw [power_series_additive_valuation_height_bounds_5 hQ.1 hR.1, hQ.2, hR.2]⟩
  | monomial n q _ =>
    obtain ⟨hq, hq'⟩ := power_series_of_polynomial_eval q
    simp only [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    refine ⟨hq.mul (hg.pow _), ?_⟩
    rw [power_series_multiplicative (f := fun t ↦ q.eval t) (g := fun t ↦ g t ^ (n + 1)) hq (hg.pow _),
      hq', power_series_of_power hg]
    simp [algebraMap_apply']

private theorem constant_coefficient_of_aeval (Q : Polynomial (Polynomial ℂ)) (u : ℂ⟦X⟧) :
    constantCoeff (Polynomial.aeval u Q) = Q.evalEval 0 (constantCoeff u) := by
  induction Q using Polynomial.induction_on with
  | C q => simp [algebraMap_apply', Polynomial.coeff_zero_eq_eval_zero, Polynomial.evalEval_C]
  | add Q R hQ hR => simp [hQ, hR]
  | monomial n q _ =>
    simp [algebraMap_apply', Polynomial.coeff_zero_eq_eval_zero, Polynomial.evalEval_C,
      Polynomial.evalEval_mul, Polynomial.evalEval_pow, Polynomial.evalEval_X]

private theorem eval_eval_eq_map_eval_valuation_height_bounds_5 (Q : Polynomial (Polynomial ℂ)) (x y : ℂ) :
    Q.evalEval x y = (Q.map (Polynomial.evalRingHom x)).eval y := by
  induction Q using Polynomial.induction_on with
  | C q => simp [Polynomial.evalEval_C]
  | add Q R hQ hR => simp [Polynomial.evalEval_add, hQ, hR]
  | monomial n q _ =>
    simp [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X]

private theorem polynomial_eval_analytic_at (q : Polynomial ℂ) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ q.eval w.1) v := by
  induction q using Polynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add q r hq hr => simpa only [Polynomial.eval_add] using hq.fun_add hr
  | monomial n a _ =>
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact analyticAt_const.fun_mul (analyticAt_fst.fun_pow _)

private theorem eval_eval_analytic_at (Q : Polynomial (Polynomial ℂ)) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ ↦ Q.evalEval w.1 w.2) v := by
  induction Q using Polynomial.induction_on with
  | C q =>
    simp only [Polynomial.evalEval_C]
    exact polynomial_eval_analytic_at q v
  | add Q R hQ hR => simpa only [Polynomial.evalEval_add] using hQ.fun_add hR
  | monomial n q hq =>
    simp only [Polynomial.evalEval_mul, Polynomial.evalEval_C, Polynomial.evalEval_pow,
      Polynomial.evalEval_X] at hq ⊢
    exact (polynomial_eval_analytic_at q v).fun_mul (analyticAt_snd.fun_pow _)

private theorem implicit_function_specialized (Q : Polynomial (Polynomial ℂ)) (u : ℂ⟦X⟧)
    (hu : Polynomial.aeval u Q = 0)
    (hd : (Polynomial.derivative Q).evalEval 0 (constantCoeff u) ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ artin_exponential_series g = u := by
  set u₀ := constantCoeff u with h_u0_le_u
  set F : ℂ × ℂ → ℂ := fun w ↦ Q.evalEval w.1 w.2 with hF
  have hFa : AnalyticAt ℂ F (0, u₀) := eval_eval_analytic_at Q _
  have cdf : ContDiffAt ℂ 1 F (0, u₀) := hFa.contDiffAt
  set d := (Polynomial.derivative Q).evalEval 0 u₀ with hd'
  have has_deriv_at_smul_single : HasFDerivAt (fun y : ℂ ↦ F (0, y))
      ((fderiv ℂ F (0, u₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)) u₀ :=
    (hFa.differentiableAt.hasFDerivAt).comp u₀ (hasFDerivAt_prodMk_right (0 : ℂ) u₀)
  have hderiv : HasDerivAt (fun y : ℂ ↦ F (0, y)) d u₀ := by
    have h := (Q.map (Polynomial.evalRingHom 0)).hasDerivAt u₀
    rw [Polynomial.derivative_map] at h
    simpa only [hF, hd', eval_eval_eq_map_eval_valuation_height_bounds_5] using h
  have heq : (fderiv ℂ F (0, u₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ) =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d :=
    has_deriv_at_smul_single.unique hderiv.hasFDerivAt
  have hinv : ((fderiv ℂ F (0, u₀)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)).IsInvertible := by
    rw [heq]
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 d hd), ?_⟩
    ext
    simp
  set g := cdf.implicitFunction one_ne_zero hinv with hg
  have hg0 : g 0 = u₀ := cdf.implicitFunction_apply_self one_ne_zero hinv
  have alg_elem_in_bot_over_alg_closed : ContDiffAt ℂ 1 g 0 := cdf.contDiffAt_implicitFunction one_ne_zero hinv
  have hga : AnalyticAt ℂ g 0 :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((alg_elem_in_bot_over_alg_closed.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt one_ne_zero)
  have hF0 : F (0, u₀) = 0 := by
    simp only [hF]
    rw [← constant_coefficient_of_aeval, hu, map_zero]
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in 𝓝 (0 : ℂ), F (t, g t) = 0 := by
    filter_upwards [cdf.eventually_apply_implicitFunction one_ne_zero hinv] with t ht
    rw [ht, hF0]
  obtain ⟨_, hT⟩ := power_series_of_polynomial_composition Q hga
  have bounded_integral_power_and_root : Polynomial.aeval (artin_exponential_series g) Q = 0 := by
    rw [← hT]
    exact power_series_of_vanishing_function homogeneous_form_eval_diophantine_approximation_main_2
  refine ⟨g, hga, ?_⟩
  have hcomp : (constantCoeff : ℂ⟦X⟧ →+* ℂ).comp (algebraMap (Polynomial ℂ) ℂ⟦X⟧) =
      Polynomial.evalRingHom 0 := by
    refine RingHom.ext fun q ↦ ?_
    simp [algebraMap_apply', Polynomial.coeff_zero_eq_eval_zero]
  refine hensels_lemma_uniqueness (Q.map (algebraMap (Polynomial ℂ) ℂ⟦X⟧)) u₀ ?_
    (by rw [constant_coeff_equals_f_zero, hg0]) rfl ?_ ?_
  · rw [Polynomial.map_map, hcomp, Polynomial.derivative_map, ← eval_eval_eq_map_eval_valuation_height_bounds_5]
    exact (Units.mk0 d hd).isUnit
  · rwa [Polynomial.eval_map_algebraMap]
  · rwa [Polynomial.eval_map_algebraMap]

private theorem algebra_map_polynomial_to_laurent (q : Polynomial ℂ) :
    algebraMap (Polynomial ℂ) ℂ⟦X⟧ q = (q : ℂ⟦X⟧) := by
  simp [algebraMap_apply']

private theorem eval_coe_eq_aeval_valuation_height_bounds_5 (P : Polynomial (Polynomial ℂ)) (a : Polynomial ℂ) :
    ((P.eval a : Polynomial ℂ) : ℂ⟦X⟧) = Polynomial.aeval (a : ℂ⟦X⟧) P := by
  induction P using Polynomial.induction_on with
  | C q => simp [algebra_map_polynomial_to_laurent]
  | add P R hP hR => simp [hP, hR]
  | monomial n q _ => simp [algebra_map_polynomial_to_laurent]

private theorem X_pow_dvd_in_polynomial {q : Polynomial ℂ} {n : ℕ} (h : X ^ n ∣ (q : ℂ⟦X⟧)) :
    Polynomial.X ^ n ∣ q := by
  rw [Polynomial.X_pow_dvd_iff]
  rw [PowerSeries.X_pow_dvd_iff] at h
  intro d hd
  simpa [Polynomial.coeff_coe] using h d hd

private theorem aeval_difference_divisibility (P : Polynomial (Polynomial ℂ)) (φ ψ : ℂ⟦X⟧) :
    φ - ψ ∣ Polynomial.aeval φ P - Polynomial.aeval ψ P := by
  simpa [Polynomial.eval_map_algebraMap] using
    Polynomial.sub_dvd_eval_sub φ ψ (P.map (algebraMap (Polynomial ℂ) ℂ⟦X⟧))

private theorem implicit_function_simple_derivative (P : Polynomial (Polynomial ℂ)) (ξ : ℂ⟦X⟧)
    (hP : Polynomial.aeval ξ P = 0) (hd : Polynomial.aeval ξ (Polynomial.derivative P) ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ artin_exponential_series f = ξ := by
  classical
  have hex : ∃ e, coeff e (Polynomial.aeval ξ (Polynomial.derivative P)) ≠ 0 := by
    by_contra h
    exact hd (PowerSeries.ext fun n ↦ by simpa using not_not.mp (not_exists.mp h n))
  set e := Nat.find hex with he
  have deriv_coeff_ne_zero : coeff e (Polynomial.aeval ξ (Polynomial.derivative P)) ≠ 0 := Nat.find_spec hex
  have h_deriv_coeff : ∀ d < e, coeff d (Polynomial.aeval ξ (Polynomial.derivative P)) = 0 :=
    fun d hd ↦ not_not.mp (Nat.find_min hex hd)
  set a : Polynomial ℂ := trunc (2 * e + 2) ξ with ha
  obtain ⟨w, hw⟩ := X_pow_n_divides_trunc_difference ξ (2 * e + 2)
  set u : ℂ⟦X⟧ := X ^ (e + 1) * w with hu
  have hξ : ξ = (a : ℂ⟦X⟧) + X ^ (e + 1) * u := by
    rw [hu, ← mul_assoc, ← pow_add, show e + 1 + (e + 1) = 2 * e + 2 by ring, ← hw]
    ring
  have hPa : Polynomial.X ^ (2 * e + 2) ∣ P.eval a := by
    refine X_pow_dvd_in_polynomial ?_
    rw [eval_coe_eq_aeval_valuation_height_bounds_5]
    have h1 := aeval_difference_divisibility P ξ a
    rw [hP, zero_sub] at h1
    exact (dvd_neg.mp ((Dvd.intro w hw.symm).trans h1))
  have hdiff : X ^ (2 * e + 2) ∣ Polynomial.aeval ξ (Polynomial.derivative P) -
      ((Polynomial.eval a (Polynomial.derivative P) : Polynomial ℂ) : ℂ⟦X⟧) := by
    rw [eval_coe_eq_aeval_valuation_height_bounds_5]
    exact (Dvd.intro w hw.symm).trans (aeval_difference_divisibility _ ξ a)
  rw [PowerSeries.X_pow_dvd_iff] at hdiff
  have hcoe : ∀ d < 2 * e + 2, (Polynomial.eval a (Polynomial.derivative P)).coeff d =
      coeff d (Polynomial.aeval ξ (Polynomial.derivative P)) := by
    intro d hd
    have := hdiff d hd
    rw [map_sub, Polynomial.coeff_coe, sub_eq_zero] at this
    exact this.symm
  have h_x_divides_deriv : Polynomial.X ^ e ∣ Polynomial.eval a (Polynomial.derivative P) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [hcoe d (by omega)]
    exact h_deriv_coeff d hd
  obtain ⟨c₀, hc₀⟩ := hPa
  obtain ⟨c₁, hc₁⟩ := h_x_divides_deriv
  have c_one_ne_zero : c₁.coeff 0 ≠ 0 := by
    have h := hcoe e (by omega)
    simp only [hc₁, Polynomial.coeff_X_pow_mul', le_refl, ite_true, Nat.sub_self] at h
    rw [h]
    exact deriv_coeff_ne_zero
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (P.map (Polynomial.C : Polynomial ℂ →+*
    Polynomial (Polynomial ℂ))) (Polynomial.C a)
    (Polynomial.C (Polynomial.X ^ (e + 1)) * Polynomial.X)
  set Q : Polynomial (Polynomial ℂ) := Polynomial.C (Polynomial.X * c₀) +
    Polynomial.C c₁ * Polynomial.X + Polynomial.C Polynomial.X * k * Polynomial.X ^ 2 with hQ
  have fiber_product_construction : Polynomial.C (Polynomial.X ^ (2 * e + 1)) * Q =
      P.comp (Polynomial.C a + Polynomial.C (Polynomial.X ^ (e + 1)) * Polynomial.X) := by
    rw [Polynomial.comp, ← Polynomial.eval_map, hk, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval₂_at_apply, hc₀, hc₁, hQ]
    simp only [map_mul, map_pow]
    ring
  have q_rewrite : Polynomial.aeval u Q = 0 := by
    have h := congrArg (Polynomial.aeval u) fiber_product_construction
    rw [map_mul, Polynomial.aeval_comp] at h
    have opaque_X_property_from_group_data : Polynomial.aeval u (Polynomial.C a + Polynomial.C (Polynomial.X ^ (e + 1)) *
        Polynomial.X) = ξ := by
      simp [algebra_map_polynomial_to_laurent, hξ]
    rw [opaque_X_property_from_group_data, hP, Polynomial.aeval_C, algebra_map_polynomial_to_laurent] at h
    refine (mul_eq_zero.mp h).resolve_left ?_
    simp [X_ne_zero]
  have hu0 : constantCoeff u = 0 := by simp [hu]
  have h_valuation_prop : (Polynomial.derivative Q).evalEval 0 (constantCoeff u) ≠ 0 := by
    rw [hu0, hQ]
    simpa [Polynomial.evalEval_C, Polynomial.evalEval_X, Polynomial.evalEval_mul,
      Polynomial.evalEval_add, Polynomial.coeff_zero_eq_eval_zero] using c_one_ne_zero
  obtain ⟨g, hg, hgu⟩ := implicit_function_specialized Q u q_rewrite h_valuation_prop
  refine ⟨fun t ↦ a.eval t + t ^ (e + 1) * g t, ?_, ?_⟩
  · exact (power_series_of_polynomial_eval a).1.add ((analyticAt_id.pow _).mul hg)
  · have hp := power_series_of_power (f := fun s : ℂ ↦ s) analyticAt_id (e + 1)
    rw [power_series_additive_valuation_height_bounds_5 (f := fun t ↦ a.eval t) (g := fun t ↦ t ^ (e + 1) * g t)
      (power_series_of_polynomial_eval a).1 ((analyticAt_id.pow _).mul hg),
      power_series_multiplicative (f := fun t ↦ t ^ (e + 1)) (analyticAt_id.pow _) hg, hp,
      power_series_of_identity, (power_series_of_polynomial_eval a).2, hgu, hξ]

private theorem implicit_function_general (P : Polynomial (Polynomial ℂ)) (hP0 : P ≠ 0)
    (ξ : ℂ⟦X⟧) (hP : Polynomial.aeval ξ P = 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ artin_exponential_series f = ξ := by
  classical
  have hex : ∃ n, ∃ Q : Polynomial (Polynomial ℂ), Q ≠ 0 ∧ Q.natDegree = n ∧
      Polynomial.aeval ξ Q = 0 := ⟨_, P, hP0, rfl, hP⟩
  obtain ⟨Q, h_log_height_nonneg, hq_exists, hQ⟩ := Nat.find_spec hex
  refine implicit_function_simple_derivative Q ξ hQ fun hD ↦ ?_
  have total_coeff_degree : Q.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at hQ h_log_height_nonneg
    rw [Polynomial.aeval_C, algebra_map_polynomial_to_laurent, Polynomial.coe_eq_zero_iff] at hQ
    exact h_log_height_nonneg (by rw [hQ, map_zero])
  have hD0 : Polynomial.derivative Q ≠ 0 :=
    fun h ↦ total_coeff_degree (Polynomial.derivative_eq_zero.mp h)
  have hlt : (Polynomial.derivative Q).natDegree < Nat.find hex :=
    hq_exists ▸ Polynomial.natDegree_derivative_lt total_coeff_degree
  exact Nat.find_min hex hlt ⟨_, hD0, rfl, hD⟩

open WeierstrassCurve

private lemma map_ring_hom_valuation_height_bounds_5 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_j0_t j₀ t).map f = weierstrass_curve_j0_t j₀ (f t) := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> ext <;> simp [map_ofNat f]

private lemma zero_delta_nonzero (j₀ : ℤ) : (weierstrass_curve_j0_t j₀ (0 : ℂ)).Δ ≠ 0 := by
  unfold weierstrass_curve_j0_t
  split_ifs <;> norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

private noncomputable def polynomial_to_laurent_series_hom : Polynomial ℂ →+* LaurentSeries ℂ :=
  (HahnSeries.ofPowerSeries ℤ ℂ).comp (Polynomial.coeToPowerSeries.ringHom)

private lemma polynomial_to_laurent_injective : Function.Injective polynomial_to_laurent_series_hom :=
  fun _ _ h ↦ Polynomial.coe_injective ℂ (HahnSeries.ofPowerSeries_injective h)

private lemma j_invariant_hahn_series_eq_map (j₀ : ℤ) :
    weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀ =
      (weierstrass_curve_j0_t j₀ (Polynomial.X : Polynomial ℂ)).map polynomial_to_laurent_series_hom := by
  rw [map_ring_hom_valuation_height_bounds_5]
  simp [polynomial_to_laurent_series_hom, weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2, HahnSeries.ofPowerSeries_X]

private lemma delta_nonzero (j₀ : ℤ) : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).Δ ≠ 0 := by
  rw [j_invariant_hahn_series_eq_map, WeierstrassCurve.map_Δ]
  refine (map_ne_zero_iff _ polynomial_to_laurent_injective).mpr fun h ↦ zero_delta_nonzero j₀ ?_
  have h0 := congrArg (Polynomial.evalRingHom (0 : ℂ)) h
  rw [← WeierstrassCurve.map_Δ, map_ring_hom_valuation_height_bounds_5, map_zero] at h0
  simpa using h0

open Classical in
private lemma torsion_point_hahn_series_root (hR : division_polynomial_vanishing) (j₀ : ℤ) (p : ℕ)
    (hp : p.Prime) (p_ge_five : 5 ≤ p) (Q : (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀).toAffine.Point) (hQ : Q ≠ 0)
    (hpQ : p • Q = 0) :
    ∃ ξ : ℂ⟦X⟧, Q.xRep 0 = HahnSeries.ofPowerSeries ℤ ℂ ξ ∧
      Polynomial.aeval ξ ((weierstrass_curve_j0_t j₀ (Polynomial.X : Polynomial ℂ)).preΨ p) = 0 := by
  set W := weierstrass_curve_j0_t j₀ (Polynomial.X : Polynomial ℂ) with hW
  set Ψ := W.preΨ p with hΨ
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hpL : (p : LaurentSeries ℂ) ≠ 0 := by
    rw [← map_natCast polynomial_to_laurent_series_hom]
    exact (map_ne_zero_iff _ polynomial_to_laurent_injective).mpr (by exact_mod_cast hp.ne_zero)
  have bounded_integral_power_and_root := (hR (LaurentSeries ℂ) (weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀) Q p (delta_nonzero j₀) hodd
    hpL hQ).mp hpQ
  set W' := weierstrass_curve_j0_t j₀ (X : ℂ⟦X⟧) with hW'
  have weierstrass_curve_map : W'.map (HahnSeries.ofPowerSeries ℤ ℂ) = weierstrass_curve_from_j_invariant_valuation_height_bounds_5_2 ℂ j₀ := by
    rw [hW', map_ring_hom_valuation_height_bounds_5, HahnSeries.ofPowerSeries_X]
  have hpS : (p : ℂ⟦X⟧) ≠ 0 := by
    rw [← map_natCast (C : ℂ →+* ℂ⟦X⟧)]
    exact (map_ne_zero_iff _ (C_injective)).mpr (by exact_mod_cast hp.ne_zero)
  have hlead : (W'.preΨ p).leadingCoeff = (p : ℂ⟦X⟧) := by
    rw [W'.leadingCoeff_preΨ (n := p) (by exact_mod_cast hpS)]
    have kernel_nonzero : ¬ Even p := Nat.not_even_iff_odd.mpr hodd
    simp [kernel_nonzero]
  have hmonic : (Polynomial.C (C ((p : ℂ)⁻¹)) * W'.preΨ p).Monic := by
    refine Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one ?_
    rw [hlead, ← map_natCast (C : ℂ →+* ℂ⟦X⟧), ← map_mul,
      inv_mul_cancel₀ (by exact_mod_cast hp.ne_zero), map_one]
  have halg : algebraMap ℂ⟦X⟧ (LaurentSeries ℂ) = HahnSeries.ofPowerSeries ℤ ℂ :=
    RingHom.ext fun y ↦ by rw [LaurentSeries.coe_algebraMap]
  have hint : IsIntegral ℂ⟦X⟧ (Q.xRep 0) := by
    refine ⟨_, hmonic, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, halg, ← Polynomial.eval_map,
      ← WeierstrassCurve.map_preΨ, weierstrass_curve_map, bounded_integral_power_and_root, mul_zero]
  obtain ⟨ξ, hξ⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [halg] at hξ
  refine ⟨ξ, hξ.symm,
    (HahnSeries.ofPowerSeries_injective : Function.Injective (HahnSeries.ofPowerSeries ℤ ℂ)) ?_⟩
  rw [map_zero, ← bounded_integral_power_and_root, ← hξ, j_invariant_hahn_series_eq_map, WeierstrassCurve.map_preΨ,
    Polynomial.eval_map, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1

private lemma main_result_lemma (hR : division_polynomial_vanishing) :
    analytic_torsion_x_coordinate := by
  classical
  intro j₀ p T x₁ _ hp p_ge_five add_order_eq_n _ k transition_matrix_existence hkp
  have hQ : k • T ≠ 0 := by
    intro h
    have := Nat.le_of_dvd transition_matrix_existence (add_order_eq_n ▸ addOrderOf_dvd_of_nsmul_eq_zero h)
    omega
  have hpQ : p • (k • T) = 0 := by
    rw [smul_comm, ← add_order_eq_n, addOrderOf_nsmul_eq_zero, smul_zero]
  obtain ⟨ξ, hξ, bounded_integral_power_and_root⟩ := torsion_point_hahn_series_root hR j₀ p hp p_ge_five (k • T) hQ hpQ
  have hΨ : (weierstrass_curve_j0_t j₀ (Polynomial.X : Polynomial ℂ)).preΨ p ≠ 0 :=
    WeierstrassCurve.preΨ_ne_zero _ (by exact_mod_cast hp.ne_zero)
  obtain ⟨f, hf, h_x_eq_xi⟩ := implicit_function_general _ hΨ ξ bounded_integral_power_and_root
  exact ⟨f, hf, by rw [hξ, h_x_eq_xi]⟩

theorem main_result_valuation_height_bounds_5_5 : analytic_torsion_x_coordinate :=
  main_result_lemma (division_polynomial_formula_implies_vanishing division_polynomial_formula_on_weierstrass_curve_valuation_height_bounds_5_2)

end valuation_height_bounds_4
