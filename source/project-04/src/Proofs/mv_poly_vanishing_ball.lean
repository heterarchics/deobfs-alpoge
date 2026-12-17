import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

private theorem mv_polynomial_vanishing_on_ball_is_zero {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (poly_family : complex_vector_main_multivariable_approximation n) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ ζ ∈ ball poly_family ε, MvPolynomial.eval ζ Q = 0) : Q = 0 := by
  set N := Q.totalDegree + 1 with card_def_2
  have hN : (0 : ℝ) < N := by positivity
  set δ : ℝ := ε / (2 * N) with h_det_eq_9
  have hδ : 0 < δ := by positivity
  have h_power_bound : (N : ℝ) * δ = ε / 2 := by rw [h_det_eq_9]; field_simp
  have h_delta_prime_bound : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
    (fun i => (Finset.range N).image fun k : ℕ => poly_family i + (k : ℂ) * (δ : ℂ)) (fun i => ?_) (fun x hx => h x ?_)
  · rw [Finset.card_image_of_injective, Finset.card_range]
    · exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree Q i)
    · intro k l exists_compatible_beta
      have kl_lower_bound : (k : ℂ) * δ = l * δ := add_left_cancel exists_compatible_beta
      exact_mod_cast mul_right_cancel₀ h_delta_prime_bound kl_lower_bound
  · rw [mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    obtain ⟨k, hk, hxk⟩ := Finset.mem_image.1 (hx i)
    rw [Pi.sub_apply, ← hxk, add_sub_cancel_left, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    nlinarith

theorem opaque_main_result_step : prop_g_weight_nonvanishing_extension_implication := by
  intro hl n r X _ U φ W hU hφ hW h_w_nonneg
  have hS := hU.1
  have threshold_bound_2 := hl.lintegral_tsum_ite_eq_change_of_vars n X U hS
  have infimum_related_value := hl.weakly_differentiable_of_norm_bounded n X U hS
  have poly_growth_holo : ∀ i, U.polynomial_growth_holomorphic (W i) := fun i => ((hl.chart_growth_finiteness n X U hS).2 φ hφ).2.2.1 (W i) (Or.inr (hW i))
  have analytic_at_squared_norm : ∀ {m : ℕ} (v : complex_vector_main_multivariable_approximation m), 0 ≤ squared_norm_sum_main_multivariable_approximation v := fun v => Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨i₀, x₀, hx₀⟩ : ∃ i₀ x₀, W i₀ x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h_w_nonneg (funext fun i => funext fun x => hcon i x)
  have x_property : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ ((hW i₀).2.1 x₀ hx)
  let q : X → Fin (n + 1) → ℂ := fun x => Fin.cons 1 (U.p x)
  let W' : Fin r × Fin (n + 1) → X → ℂ := fun k x => W k.1 x * q x k.2
  have hq : ∀ j, U.polynomial_growth_holomorphic fun x => q x j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact infimum_related_value.2.2.1 _ _ (infimum_related_value.1 (MvPolynomial.C 1)) (fun x _ => by simp [q])
    · exact infimum_related_value.2.2.1 _ _ (infimum_related_value.1 (MvPolynomial.X j)) (fun x _ => by simp [q])
  have polynomial_growth_2 : ∀ k, U.polynomial_growth_holomorphic (W' k) := fun k => (infimum_related_value.2.1 _ _ (poly_growth_holo k.1) (hq k.2)).2
  have quotient_submul_formula : ∀ x, le_sq_bound W' x = le_sq_bound W x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) := by
    intro x
    simp only [height_bound_conjectures_2.le_sq_bound, squared_norm_sum_main_multivariable_approximation, W', q, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
      Finset.sum_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow]
  have hind : U.Indep (W' ∘ fun j : Fin n => (i₀, j.succ)) (W' (i₀, 0)) := by
    intro Q hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨O, σ, hσ, h_x_ne_zero, h_val_ge_one, hdiff⟩ := (threshold_bound_2.2.2.2.2.1 (W i₀)).1 (hW i₀).1 x₀ x_property
    have deriv_pair : O ∈ 𝓝 (U.p x₀) := hσ.1.mem_nhds h_x_ne_zero
    have hcont : ContinuousAt (W i₀ ∘ σ) (U.p x₀) := hdiff.continuousOn.continuousAt deriv_pair
    have eventually_in_open : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O := deriv_pair
    have kernel_nonzero : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O ∧ W i₀ (σ ζ) ≠ 0 :=
      eventually_in_open.and (hcont.eventually_ne (by simpa [h_val_ge_one] using hx₀))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 kernel_nonzero
    apply hQ
    refine mv_polynomial_vanishing_on_ball_is_zero Q (U.p x₀) hε fun ζ hζ => ?_
    obtain ⟨h_nhds, h_ball⟩ := hball ζ hζ
    have complex_sign_to_zmod2 := hcon (σ ζ) (hσ.2.2 ζ h_nhds).1 (by simpa [W', q] using h_ball)
    convert complex_sign_to_zmod2 using 2
    congr 1
    funext j
    simp [W', q, (hσ.2.2 ζ h_nhds).2, h_ball]
  obtain ⟨V, J, h, C, hV, hh, hbound⟩ :=
    hl.exact_transcendence_degree_integrality n X U (Fin r × Fin (n + 1)) W' (i₀, 0) (fun j => (i₀, j.succ)) hU polynomial_growth_2 hind
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, _, prime_spec, _⟩ := hV.2.2.1
    intro x hx
    rw [prime_spec] at hx
    exact hx.1
  choose idempotent_decomposition_properties solution_bundle_eq using fun i => (hW i).2.2
  have h_quotient_norm_sq : ∀ x ∈ U.Ω, le_sq_bound W x ≤ (∑ i, idempotent_decomposition_properties i) * Real.exp (φ x) := by
    intro x hx
    rw [Finset.sum_mul]
    show ∑ i, ‖W i x‖ ^ 2 ≤ _
    exact Finset.sum_le_sum fun i _ => solution_bundle_eq i x hx
  refine ⟨V, h, C, ⟨⟨J, hV⟩, V.Ω.indicator h, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx h,
    C * ∑ i, idempotent_decomposition_properties i, fun x hx => ?_⟩, ?_⟩, hh, fun x hx => ⟨(hbound x hx).1, quotient_submul_formula x ▸ (hbound x hx).2.1⟩⟩
  · refine ((hV.2.2.2.1 h hh).1 O σ hσ).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · rw [indicator_of_mem hx]
    obtain ⟨hhx, -, bound_monotone_exponent⟩ := hbound x hx
    rw [quotient_submul_formula x] at bound_monotone_exponent
    have hu : 0 < 1 + squared_norm_sum_main_multivariable_approximation (U.p x) := by linarith [analytic_at_squared_norm (U.p x)]
    have ha : 0 < 1 + squared_norm_sum_main_multivariable_approximation (V.p x) := by linarith [analytic_at_squared_norm (V.p x)]
    have h_sqrt_pos : 0 ≤ le_sq_bound W x := analytic_at_squared_norm _
    have hlhs : 0 < ‖h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) := by positivity
    have hC : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_nonneg h_sqrt_pos hu.le)
      linarith
    have key : ‖h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ≤ C * (∑ i, idempotent_decomposition_properties i) * (Real.exp (φ x) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) := by
      calc ‖h x‖ ^ 2 * (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) ≤ C * (le_sq_bound W x * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) := bound_monotone_exponent
        _ ≤ C * ((∑ i, idempotent_decomposition_properties i) * Real.exp (φ x) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_quotient_norm_sq x (hVU hx)) hu.le) hC
        _ = _ := by ring
    have exp_nilpotent_intertiner : Real.exp ((φ + U.α - V.α) x) = Real.exp (φ x) * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) / (1 + squared_norm_sum_main_multivariable_approximation (V.p x)) := by
      simp only [Pi.add_apply, Pi.sub_apply, structure_with_polynomial_data.α, Real.exp_sub, Real.exp_add, Real.exp_log hu, Real.exp_log ha]
    rw [exp_nilpotent_intertiner, mul_div_assoc', le_div_iff₀ ha]
    exact key
  · obtain ⟨x, hx⟩ := hV.2.1
    intro heq
    have hx0 := congrFun heq x
    rw [indicator_of_mem hx] at hx0
    exact (hbound x hx).1 hx0

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
