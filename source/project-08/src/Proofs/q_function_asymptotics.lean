module
public import Proofs.eisenstein_series_derivatives
public import Proofs.j_invariant_eta

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries Complex Filter Topology

private theorem q_function_times_exponential_tends_to_one {g : ℝ → ℂ} (hg : Tendsto (fun y ↦ (g y).im) atTop atTop) :
    Tendsto (fun y ↦ j_invariant_valuation_height_bounds_5 (g y) * cexp (2 * Real.pi * I * g y)) atTop (𝓝 1) :=
  j_times_q_tends_to_one.comp (tendsto_comap_iff.mpr hg)

private theorem imaginary_part_shifted_by_m_over_p_tends_to_infinity {p : ℕ} (hp0 : 0 < p) (m : ℕ) :
    Tendsto (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) atTop atTop := by
  have e : (fun y : ℝ ↦ (((y : ℂ) * I + m) / p).im) = fun y : ℝ ↦ y / (p : ℝ) := by
    funext y
    simp [Complex.div_natCast_im]
  rw [e]
  exact tendsto_id.atTop_div_const (Nat.cast_pos.mpr hp0)

private theorem q_function_distinct_residues {p : ℕ} (hp0 : 0 < p) {k l : ℕ} (hk : k < p) (hl : l < p)
    (exists_compatible_beta : k ≠ l) :
    ∀ᶠ y : ℝ in atTop,
      j_invariant_valuation_height_bounds_5 ((y * I + k) / p) ≠ j_invariant_valuation_height_bounds_5 ((y * I + l) / p) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  set ω := cexp (2 * Real.pi * I * (((k : ℂ) - l) / p)) with hω
  have omega_bound : ω ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    rw [mul_comm (n : ℂ)] at hn
    have h2 := mul_left_cancel₀ hpi hn
    rw [div_eq_iff hp'] at h2
    have h3 : (k : ℤ) - l = n * p := by exact_mod_cast h2
    have hk' : (k : ℤ) < p := by exact_mod_cast hk
    have hl' : (l : ℤ) < p := by exact_mod_cast hl
    have transition_matrix_existence : (0 : ℤ) ≤ k := by positivity
    have h_last_bound : (0 : ℤ) ≤ l := by positivity
    rcases lt_trichotomy n 0 with quadratic_form_real_part_nonnegativity | quadratic_form_real_part_nonnegativity | quadratic_form_real_part_nonnegativity
    · nlinarith
    · subst quadratic_form_real_part_nonnegativity
      simp only [zero_mul, sub_eq_zero] at h3
      exact exists_compatible_beta (by exact_mod_cast h3)
    · nlinarith
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * ((y * I + k) / p)) =
      cexp (2 * Real.pi * I * ((y * I + l) / p)) * ω := by
    intro y
    rw [hω, ← Complex.exp_add]
    congr 1
    ring
  have hF := (q_function_times_exponential_tends_to_one (imaginary_part_shifted_by_m_over_p_tends_to_infinity hp0 k)).sub
    ((q_function_times_exponential_tends_to_one (imaginary_part_shifted_by_m_over_p_tends_to_infinity hp0 l)).mul_const ω)
  rw [one_mul] at hF
  have one_minus_omega_ne : (1 : ℂ) - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm omega_bound)
  filter_upwards [hF.eventually (eventually_ne_nhds one_minus_omega_ne)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem q_function_p_times_i_neq_shifted {p : ℕ} (hp : 2 ≤ p) (k : ℕ) :
    ∀ᶠ y : ℝ in atTop, j_invariant_valuation_height_bounds_5 (p * (y * I)) ≠ j_invariant_valuation_height_bounds_5 ((y * I + k) / p) := by
  have hp0 : 0 < p := by omega
  have h_has_fderiv_2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinf : Tendsto (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((p : ℂ) * ((y : ℂ) * I)).im) = fun y ↦ (p : ℝ) * y := by
      funext y
      simp
    rw [e]
    exact tendsto_id.const_mul_atTop (Nat.cast_pos.mpr hp0)
  set c : ℝ := 2 * Real.pi / p - 2 * Real.pi * p with hc
  have hc_neg : c < 0 := by
    have h1 : 2 * Real.pi / p ≤ Real.pi := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have h2 : 4 * Real.pi ≤ 2 * Real.pi * p := by nlinarith [Real.pi_pos]
    rw [hc]
    nlinarith [Real.pi_pos]
  set R : ℝ → ℂ := fun y ↦
    cexp (2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p)) with r_def
  have hR : Tendsto R atTop (𝓝 0) := by
    have e : ∀ y : ℝ, 2 * Real.pi * I * (p * (y * I)) - 2 * Real.pi * I * ((y * I + k) / p) =
        ((y * c : ℝ) : ℂ) + (-(2 * Real.pi * I * k / p)) := by
      intro y
      rw [hc]
      push_cast
      linear_combination (2 * Real.pi * p * y - 2 * Real.pi * y / p) * I_sq
    have e2 : R = fun y : ℝ ↦ ((Real.exp (y * c) : ℝ) : ℂ) * cexp (-(2 * Real.pi * I * k / p)) := by
      funext y
      simp only [r_def, e, Complex.exp_add, Complex.ofReal_exp]
    rw [e2]
    have h1 : Tendsto (fun y : ℝ ↦ Real.exp (y * c)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hc_neg)
    have h2 := ((Complex.continuous_ofReal.tendsto 0).comp h1).mul_const
      (cexp (-(2 * Real.pi * I * k / p)))
    simpa using h2
  have hE : ∀ y : ℝ, cexp (2 * Real.pi * I * (p * (y * I))) =
      cexp (2 * Real.pi * I * ((y * I + k) / p)) * R y := by
    intro y
    simp only [r_def]
    rw [← Complex.exp_add]
    congr 1
    ring
  have hF := (q_function_times_exponential_tends_to_one hinf).sub
    ((q_function_times_exponential_tends_to_one (imaginary_part_shifted_by_m_over_p_tends_to_infinity hp0 k)).mul hR)
  have eval_sum_result : (1 : ℂ) - 1 * 0 ≠ 0 := by norm_num
  filter_upwards [hF.eventually (eventually_ne_nhds eval_sum_result)] with y hy heq
  apply hy
  rw [heq, hE]
  ring

private theorem q_function_on_pure_imaginary_tends_to_infinity :
    Tendsto (fun y : ℝ ↦ ‖j_invariant_valuation_height_bounds_5 (y * I)‖) atTop atTop := by
  have hasFDeriv_im_of_hasDerivAt : Tendsto (fun y : ℝ ↦ ((y : ℂ) * I).im) atTop atTop := by
    have e : (fun y : ℝ ↦ ((y : ℂ) * I).im) = id := by
      funext y
      simp
    rw [e]
    exact tendsto_id
  have hT := (q_function_times_exponential_tends_to_one hasFDeriv_im_of_hasDerivAt).norm
  rw [norm_one] at hT
  have e : ∀ y : ℝ, ‖j_invariant_valuation_height_bounds_5 (y * I)‖ =
      ‖j_invariant_valuation_height_bounds_5 (y * I) * cexp (2 * Real.pi * I * (y * I))‖ *
        Real.exp (2 * Real.pi * y) := by
    intro y
    rw [norm_mul, Complex.norm_exp, mul_assoc, ← Real.exp_add]
    have : (2 * Real.pi * I * (y * I)).re + 2 * Real.pi * y = 0 := by
      simp
    rw [this, Real.exp_zero, mul_one]
  simp_rw [e]
  exact hT.pos_mul_atTop one_pos
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by positivity)))

open MvPolynomial in
private theorem mv_polynomial_vanishing_on_infinite_set_is_zero {p : ℕ} {A : MvPolynomial (Fin 2) ℂ}
    (hA : A.degreeOf 1 ≤ p) {S : Set ℂ} (hS : S.Infinite)
    (h : ∀ x ∈ S, ∃ f : Fin (p + 1) → ℂ, Function.Injective f ∧ ∀ i, eval ![x, f i] A = 0) :
    A = 0 := by
  set A' := rename (Equiv.swap (0 : Fin 2) 1) A with hA'
  set B := finSuccEquiv ℂ 1 A' with hB
  have total_coeff_degree : B.natDegree ≤ p := by
    have height_zero_one_bound := degreeOf_rename_of_injective (p := A) (Equiv.injective (Equiv.swap (0 : Fin 2) 1)) 1
    rw [Equiv.swap_apply_right] at height_zero_one_bound
    rw [hB, natDegree_finSuccEquiv, hA', height_zero_one_bound]
    exact hA
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ x y : ℂ, Polynomial.eval y (Polynomial.map (eval ![x]) B) = eval ![x, y] A := by
    intro x y
    rw [hB, ← eval_eq_eval_mv_eval', hA', eval_rename]
    have boolean_component_weight : (Fin.cons y ![x] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) : Fin 2 → ℂ) = ![x, y] := by
      funext i
      fin_cases i <;> rfl
    rw [boolean_component_weight]
  have hcoeff : ∀ m, B.coeff m = 0 := by
    intro m
    apply funext_set (fun _ ↦ S) (fun _ ↦ hS)
    intro v boolean_component_weight
    have cons_le_sum_pairs : v 0 ∈ S := boolean_component_weight 0 (Set.mem_univ _)
    obtain ⟨f, hf, bounded_integral_power_and_root⟩ := h (v 0) cons_le_sum_pairs
    have hQ : Polynomial.map (eval ![v 0]) B = 0 := by
      refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hf (fun i ↦ ?_) ?_
      · rw [homogeneous_form_eval_diophantine_approximation_main_2]
        exact bounded_integral_power_and_root i
      · rw [Fintype.card_fin]
        exact lt_of_le_of_lt (Polynomial.natDegree_map_le.trans total_coeff_degree) (Nat.lt_succ_self p)
    have hm := congrArg (fun q ↦ Polynomial.coeff q m) hQ
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hm
    have hv1 : v = ![v 0] := by
      funext i
      fin_cases i
      rfl
    rw [map_zero, hv1]
    exact hm
  have hB0 : B = 0 := Polynomial.ext fun m ↦ by rw [hcoeff m, Polynomial.coeff_zero]
  have h_poly_coeff_nonneg : A' = 0 := (finSuccEquiv ℂ 1).injective (by rw [← hB, hB0, map_zero])
  exact rename_injective _ (Equiv.injective _) (by rw [map_zero]; exact h_poly_coeff_nonneg)

private theorem linear_fraction_nonzero {a b c d : ℤ} (det_bound_divisibility : a * d - b * c ≠ 0) {τ : ℂ}
    (hτ : 0 < τ.im) : (c : ℂ) * τ + d ≠ 0 := by
  intro h
  have hasFDeriv_im_of_hasDerivAt : (c : ℝ) * τ.im = 0 := by simpa using congrArg Complex.im h
  have hc : c = 0 := by exact_mod_cast (mul_eq_zero.mp hasFDeriv_im_of_hasDerivAt).resolve_right hτ.ne'
  subst hc
  have hd : d = 0 := by exact_mod_cast (by simpa using h : (d : ℂ) = 0)
  simp [hd] at det_bound_divisibility

private theorem linear_fraction_preserves_upper_half_plane {a b c d : ℤ} (det_bound_divisibility : 0 < a * d - b * c) {τ : ℂ}
    (hτ : 0 < τ.im) : 0 < (moebius_transform a b c d τ).im := by
  have hw := linear_fraction_nonzero det_bound_divisibility.ne' hτ
  have hn : 0 < Complex.normSq ((c : ℂ) * τ + d) := Complex.normSq_pos.mpr hw
  have key : (moebius_transform a b c d τ).im =
      ((a * d - b * c : ℤ) : ℝ) * τ.im / Complex.normSq ((c : ℂ) * τ + d) := by
    rw [moebius_transform, Complex.div_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im]
    push_cast
    field_simp
    ring
  rw [key]
  exact div_pos (mul_pos (by exact_mod_cast det_bound_divisibility) hτ) hn

private theorem linear_fraction_analytic {a b c d : ℤ} {τ : ℂ} (hτ : (c : ℂ) * τ + d ≠ 0) :
    AnalyticAt ℂ (moebius_transform a b c d) τ := by
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ (a : ℂ) * z + b) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  have h2 : AnalyticAt ℂ (fun z : ℂ ↦ (c : ℂ) * z + d) τ :=
    (analyticAt_const.mul analyticAt_id).add analyticAt_const
  exact h1.div h2 hτ

private theorem mv_polynomial_eval_analytic_valuation_height_bounds_5 {f g : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z)
    (hg : AnalyticAt ℂ g z) (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun τ ↦ MvPolynomial.eval ![f τ, g τ] A) z := by
  induction A using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hP.mul ?_
    fin_cases i
    · simpa using hf
    · simpa using hg

private theorem linear_fraction_composition {a b c d x y z w : ℤ} {τ : ℂ} (h₁ : (z : ℂ) * τ + w ≠ 0) :
    moebius_transform a b c d (moebius_transform x y z w τ) =
      moebius_transform (a * x + b * z) (a * y + b * w) (c * x + d * z) (c * y + d * w) τ := by
  have e₁ : (a : ℂ) * ((x * τ + y) / (z * τ + w)) + b =
      ((a * x + b * z) * τ + (a * y + b * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  have e₂ : (c : ℂ) * ((x * τ + y) / (z * τ + w)) + d =
      ((c * x + d * z) * τ + (c * y + d * w)) / (z * τ + w) := by
    rw [eq_div_iff h₁, add_mul, mul_assoc, div_mul_cancel₀ _ h₁]
    ring
  simp only [moebius_transform]
  rw [e₁, e₂, div_div_div_cancel_right₀ h₁]
  push_cast
  ring

private theorem q_function_periodic (k : ℤ) {τ : ℂ} (hτ : 0 < τ.im) :
    j_invariant_valuation_height_bounds_5 (τ + k) = j_invariant_valuation_height_bounds_5 τ := by
  have := j_invariant_sl2z_invariance_valuation_height_bounds_5_3 (a := 1) (b := k) (c := 0) (d := 1) (by ring) hτ
  simpa [moebius_transform] using this

private theorem neg_inv_tau_has_positive_im {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  simpa [moebius_transform] using linear_fraction_preserves_upper_half_plane (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) hτ

private theorem j_invariant_neg_inverse_symmetry {τ : ℂ} (hτ : 0 < τ.im) :
    j_invariant_valuation_height_bounds_5 (-1 / τ) = j_invariant_valuation_height_bounds_5 τ := by
  have := j_invariant_sl2z_invariance_valuation_height_bounds_5_3 (a := 0) (b := -1) (c := 1) (d := 0) (by ring) hτ
  simpa [moebius_transform] using this

private theorem nat_mul_tau_has_positive_im {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < ((p : ℂ) * τ).im := by
  simpa using mul_pos (Nat.cast_pos.mpr hp) hτ

private theorem tau_div_nat_has_positive_im {p : ℕ} (hp : 0 < p) {τ : ℂ} (hτ : 0 < τ.im) :
    0 < (τ / (p : ℂ)).im := by
  simpa using div_pos hτ (Nat.cast_pos.mpr hp)

private theorem analytic_continuation_modular_poly {p : ℕ} (hp0 : 0 < p) {a b c d : ℤ}
    (det_bound_divisibility : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ} {τ₀ : ℂ} (h_tau0_nonneg : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ)] A = 0 := by
  have hdet' : 0 < a * d - b * c := by rw [det_bound_divisibility]; exact_mod_cast hp0
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have han : AnalyticOnNhd ℂ (fun τ ↦ MvPolynomial.eval
      ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ)] A) {z : ℂ | 0 < z.im} :=
    fun τ hτ ↦ mv_polynomial_eval_analytic_valuation_height_bounds_5 (j_invariant_analytic hτ)
      ((j_invariant_analytic (linear_fraction_preserves_upper_half_plane hdet' hτ)).comp
        (linear_fraction_analytic (linear_fraction_nonzero hdet'.ne' hτ))) A
  intro τ hτ
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h_tau0_nonneg h hτ

private theorem modular_poly_prime_dichotomy {p : ℕ} (hp : p.Prime) {a b c d : ℤ}
    (det_bound_divisibility : a * d - b * c = p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ)] A = 0) :
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (p * τ)] A = 0) ∨
    (∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (τ / p)] A = 0) := by
  have hcd : c ≠ 0 ∨ d ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    rw [hc.1, hc.2] at det_bound_divisibility
    simp at det_bound_divisibility
    exact hp.ne_zero (by exact_mod_cast det_bound_divisibility.symm)
  set value_group_of_poly := Int.gcd c d with hgn
  have pow_g_plus_one_pos : 0 < value_group_of_poly := Int.gcd_pos_iff.mpr hcd
  have h_bezout : (value_group_of_poly : ℤ) = c * Int.gcdA c d + d * Int.gcdB c d := Int.gcd_eq_gcd_ab c d
  obtain ⟨c', hc'⟩ : (value_group_of_poly : ℤ) ∣ c := Int.gcd_dvd_left c d
  obtain ⟨d', hd'⟩ : (value_group_of_poly : ℤ) ∣ d := Int.gcd_dvd_right c d
  have hg0 : (value_group_of_poly : ℤ) ≠ 0 := by exact_mod_cast pow_g_plus_one_pos.ne'
  have hγ : d' * Int.gcdB c d - Int.gcdA c d * (-c') = 1 := by
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    calc (value_group_of_poly : ℤ) * (d' * Int.gcdB c d - Int.gcdA c d * -c')
        = (value_group_of_poly * c') * Int.gcdA c d + (value_group_of_poly * d') * Int.gcdB c d := by ring
      _ = c * Int.gcdA c d + d * Int.gcdB c d := by rw [← hc', ← hd']
      _ = value_group_of_poly := h_bezout.symm
  set α := a * d' - b * c' with hα
  set β := a * Int.gcdA c d + b * Int.gcdB c d with hβ
  have h_root_field : α * value_group_of_poly = p := by rw [← det_bound_divisibility, hα, hc', hd']; ring
  have hcomp : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 ((α * τ + β) / value_group_of_poly)] A = 0 := by
    intro τ hτ
    have h_sigma_gamma_pos : 0 < d' * Int.gcdB c d - Int.gcdA c d * (-c') := by rw [hγ]; norm_num
    have hσ := linear_fraction_preserves_upper_half_plane h_sigma_gamma_pos hτ
    have h1 := h _ hσ
    rw [j_invariant_sl2z_invariance_valuation_height_bounds_5_3 hγ hτ,
      linear_fraction_composition (linear_fraction_nonzero h_sigma_gamma_pos.ne' hτ)] at h1
    have e1 : c * d' + d * -c' = 0 := by rw [hc', hd']; ring
    have e2 : c * Int.gcdA c d + d * Int.gcdB c d = value_group_of_poly := h_bezout.symm
    rw [e1, e2] at h1
    have eval_rename_sum_inr_eq_aeval_map : moebius_transform (a * d' + b * -c') (a * Int.gcdA c d + b * Int.gcdB c d) 0 value_group_of_poly τ =
        (α * τ + β) / value_group_of_poly := by
      simp only [moebius_transform, hα, hβ]
      push_cast
      ring
    rwa [eval_rename_sum_inr_eq_aeval_map] at h1
  have hdvd : value_group_of_poly ∣ p := by
    have : (value_group_of_poly : ℤ) ∣ (p : ℤ) := ⟨α, by rw [← h_root_field]; ring⟩
    exact_mod_cast this
  rcases hp.eq_one_or_self_of_dvd value_group_of_poly hdvd with h1 | h1
  · left
    intro τ hτ
    have h_alpha_eq_p : (α : ℂ) = p := by
      have : α = p := by simpa [h1] using h_root_field
      rw [this]; push_cast; ring
    have := hcomp τ hτ
    rw [h1, h_alpha_eq_p] at this
    simp only [Nat.cast_one, div_one] at this
    rwa [q_function_periodic β (nat_mul_tau_has_positive_im hp.pos hτ)] at this
  · right
    intro τ hτ
    have hα1 : (α : ℂ) = 1 := by
      have : α * p = 1 * p := by rw [one_mul]; simpa [h1] using h_root_field
      have := mul_right_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0) this
      rw [this]; push_cast; ring
    have hτ' : 0 < (τ + ((-β : ℤ) : ℂ)).im := by simpa using hτ
    have := hcomp _ hτ'
    rw [hα1, h1, q_function_periodic (-β) hτ] at this
    have e : (1 * (τ + ((-β : ℤ) : ℂ)) + β) / ((p : ℤ) : ℂ) = τ / p := by push_cast; ring
    simpa [e] using this

private theorem div_to_mul_modular_poly {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (τ / p)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (p * τ)] A = 0 := by
  intro τ hτ
  have h1 := h _ (neg_inv_tau_has_positive_im hτ)
  have hpτ := nat_mul_tau_has_positive_im hp0 hτ
  have kernel_nonzero : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have e : -1 / τ / (p : ℂ) = -1 / (p * τ) := by
    field_simp
  rw [j_invariant_neg_inverse_symmetry hτ, e, j_invariant_neg_inverse_symmetry hpτ] at h1
  exact h1

private theorem mul_to_div_modular_poly {p : ℕ} (hp0 : 0 < p) {A : MvPolynomial (Fin 2) ℂ}
    (h : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (p * τ)] A = 0) :
    ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (τ / p)] A = 0 := by
  intro τ hτ
  have h1 := h _ (neg_inv_tau_has_positive_im hτ)
  have tau_norm_pos := tau_div_nat_has_positive_im hp0 hτ
  have kernel_nonzero : τ ≠ 0 := fun h0 ↦ by simp [h0] at hτ
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have e : (p : ℂ) * (-1 / τ) = -1 / (τ / p) := by
    field_simp
  rw [j_invariant_neg_inverse_symmetry hτ, e, j_invariant_neg_inverse_symmetry tau_norm_pos] at h1
  exact h1

theorem modular_poly_vanishes_identically {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (det_bound_divisibility : a * d - b * c = p)
    {A : MvPolynomial (Fin 2) ℂ} (hA : A.degreeOf 1 ≤ p) {τ₀ : ℂ} (h_tau0_nonneg : 0 < τ₀.im)
    (h : ∀ᶠ τ in 𝓝 τ₀,
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ)] A = 0) :
    A = 0 := by
  have hp0 : 0 < p := hp.pos
  have cubic_diophantine_bound_for_helper_fn := analytic_continuation_modular_poly hp0 det_bound_divisibility h_tau0_nonneg h
  have hmul : ∀ τ : ℂ, 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 (p * τ)] A = 0 := by
    rcases modular_poly_prime_dichotomy hp det_bound_divisibility cubic_diophantine_bound_for_helper_fn with h1 | h1
    · exact h1
    · exact div_to_mul_modular_poly hp0 h1
  have log_height_division_bound := mul_to_div_modular_poly hp0 hmul
  have hk : ∀ (k : ℕ) (τ : ℂ), 0 < τ.im →
      MvPolynomial.eval ![j_invariant_valuation_height_bounds_5 τ, j_invariant_valuation_height_bounds_5 ((τ + k) / p)] A = 0 := by
    intro k τ hτ
    have h_tau_fixed : 0 < (τ + ((k : ℤ) : ℂ)).im := by simpa using hτ
    have := log_height_division_bound _ h_tau_fixed
    rw [q_function_periodic k hτ] at this
    simpa using this
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ y : ℝ in atTop, 0 < y ∧
      (∀ k l : Fin p, k ≠ l → j_invariant_valuation_height_bounds_5 ((y * I + (k : ℕ)) / p) ≠
        j_invariant_valuation_height_bounds_5 ((y * I + (l : ℕ)) / p)) ∧
      ∀ k : Fin p, j_invariant_valuation_height_bounds_5 (p * (y * I)) ≠ j_invariant_valuation_height_bounds_5 ((y * I + (k : ℕ)) / p) := by
    refine (eventually_gt_atTop 0).and ((Filter.eventually_all.mpr fun k ↦
      Filter.eventually_all.mpr fun l ↦ ?_).and
        (Filter.eventually_all.mpr fun k ↦ q_function_p_times_i_neq_shifted hp.two_le k))
    by_cases exists_compatible_beta : k = l
    · exact Filter.Eventually.of_forall fun y h ↦ absurd exists_compatible_beta h
    · exact (q_function_distinct_residues hp0 k.2 l.2 (fun h ↦ exists_compatible_beta (Fin.ext h))).mono
        fun y hy _ ↦ hy
  obtain ⟨Y, hY⟩ := eventually_atTop.mp homogeneous_form_eval_diophantine_approximation_main_2
  have hS : ((fun y : ℝ ↦ j_invariant_valuation_height_bounds_5 (y * I)) '' Set.Ici Y).Infinite := by
    intro hfin
    obtain ⟨R, hR⟩ := hfin.isBounded.exists_norm_le
    obtain ⟨y, hy1, hy2⟩ :=
      ((q_function_on_pure_imaginary_tends_to_infinity.eventually_gt_atTop R).and (eventually_ge_atTop Y)).exists
    exact absurd (hR _ ⟨y, hy2, rfl⟩) (not_le.mpr hy1)
  apply mv_polynomial_vanishing_on_infinite_set_is_zero hA hS
  rintro x ⟨y, hy, rfl⟩
  obtain ⟨hy0, exists_compatible_beta, hinf⟩ := hY y hy
  have hyI : 0 < ((y : ℂ) * I).im := by simpa using hy0
  refine ⟨Fin.cons (j_invariant_valuation_height_bounds_5 (p * (y * I)))
    (fun k : Fin p ↦ j_invariant_valuation_height_bounds_5 ((y * I + (k : ℕ)) / p)), ?_, ?_⟩
  · rw [Fin.cons_injective_iff]
    refine ⟨?_, fun k l kl_lower_bound ↦ ?_⟩
    · rintro ⟨k, hk⟩
      exact hinf k hk.symm
    · by_contra kernel_nonzero
      exact exists_compatible_beta k l kernel_nonzero kl_lower_bound
  · intro i
    refine Fin.cases ?_ (fun k ↦ ?_) i
    · simpa using hmul _ hyI
    · simpa using hk k _ hyI

end valuation_height_bounds_4
