module
public import Proofs.eisenstein_series_derivatives

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries Complex Filter Topology

private lemma chain_rule_derivatives_up_to_third {f g : ℂ → ℂ} {z : ℂ} (hg : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ g w)
    (hf : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w)) :
    deriv (f ∘ g) z = deriv f (g z) * deriv g z ∧
    deriv (deriv (f ∘ g)) z =
      deriv (deriv f) (g z) * deriv g z ^ 2 + deriv f (g z) * deriv (deriv g) z ∧
    deriv (deriv (deriv (f ∘ g))) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
  have hfg := hg.and hf
  have h1 : deriv (f ∘ g) =ᶠ[𝓝 z] fun w ↦ deriv f (g w) * deriv g w := by
    filter_upwards [hfg] with w hw
    exact deriv_comp w hw.2.differentiableAt hw.1.differentiableAt
  have h2 : deriv (fun w ↦ deriv f (g w) * deriv g w) =ᶠ[𝓝 z] fun w ↦
      deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w := by
    filter_upwards [hfg] with w hw
    have e1 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g w) * deriv g w) w :=
      hw.2.deriv.differentiableAt.hasDerivAt.comp w hw.1.differentiableAt.hasDerivAt
    have e2 : HasDerivAt (deriv g) (deriv (deriv g) w) w := hw.1.deriv.differentiableAt.hasDerivAt
    have eval_rename_sum_inr_eq_aeval_map : HasDerivAt (fun w ↦ deriv f (g w) * deriv g w)
        (deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w) w := by
      convert e1.mul e2 using 1
      ring
    exact eval_rename_sum_inr_eq_aeval_map.deriv
  have h3 : deriv (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
      deriv f (g w) * deriv (deriv g) w) z =
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
        3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
        deriv f (g z) * deriv (deriv (deriv g)) z := by
    obtain ⟨h_cond, hfz⟩ := hfg.self_of_nhds
    have a1 : HasDerivAt (fun w ↦ deriv (deriv f) (g w))
        (deriv (deriv (deriv f)) (g z) * deriv g z) z :=
      hfz.deriv.deriv.differentiableAt.hasDerivAt.comp z h_cond.differentiableAt.hasDerivAt
    have a2 : HasDerivAt (fun w ↦ deriv f (g w)) (deriv (deriv f) (g z) * deriv g z) z :=
      hfz.deriv.differentiableAt.hasDerivAt.comp z h_cond.differentiableAt.hasDerivAt
    have a3 : HasDerivAt (deriv g) (deriv (deriv g) z) z := h_cond.deriv.differentiableAt.hasDerivAt
    have a_le_t_minus_invR_times_J_with_Q : HasDerivAt (deriv (deriv g)) (deriv (deriv (deriv g)) z) z :=
      h_cond.deriv.deriv.differentiableAt.hasDerivAt
    have ackermann_bound_by_A : HasDerivAt (fun w ↦ deriv (deriv f) (g w) * deriv g w ^ 2 +
        deriv f (g w) * deriv (deriv g) w)
        (deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
          3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
          deriv f (g z) * deriv (deriv (deriv g)) z) z := by
      convert (a1.mul (a3.pow 2)).add (a2.mul a_le_t_minus_invR_times_J_with_Q) using 1
      simp only [Pi.pow_apply]
      push_cast
      ring
    exact ackermann_bound_by_A.deriv
  exact ⟨h1.eq_of_nhds, h1.deriv_eq.trans h2.eq_of_nhds, (h1.deriv.trans h2).deriv_eq.trans h3⟩

private lemma mobius_transform_Schwarzian_vanishes {a b c d : ℤ} {z : ℂ} (hz : (c : ℂ) * z + d ≠ 0) :
    2 * deriv (moebius_transform a b c d) z * deriv (deriv (deriv (moebius_transform a b c d))) z -
      3 * deriv (deriv (moebius_transform a b c d)) z ^ 2 = 0 := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = (a : ℂ) * d - b * c := ⟨_, rfl⟩
  have ev : ∀ᶠ w in 𝓝 z, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) z).eventually_ne hz
  have hl : ∀ w : ℂ, HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w + d) c w := fun w ↦ by
    simpa using ((hasDerivAt_id' w).const_mul (c : ℂ)).add_const (d : ℂ)
  have h1 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (moebius_transform a b c d) (δ / ((c : ℂ) * w + d) ^ 2) w := fun w hw ↦ by
    have ha : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w + b) a w := by
      simpa using ((hasDerivAt_id' w).const_mul (a : ℂ)).add_const (b : ℂ)
    have := ha.div (hl w) hw
    convert this using 1
    · funext τ
      rfl
    · rw [hδ]
      ring
  have h2 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2)
        (-2 * c * δ / ((c : ℂ) * w + d) ^ 3) w := fun w hw ↦ by
    have := (hasDerivAt_const w δ).div ((hl w).pow 2) (pow_ne_zero 2 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have h3 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 →
      HasDerivAt (fun w : ℂ ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3)
        (6 * c ^ 2 * δ / ((c : ℂ) * w + d) ^ 4) w := fun w hw ↦ by
    have := (hasDerivAt_const w (-2 * c * δ)).div ((hl w).pow 3) (pow_ne_zero 3 hw)
    convert this using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast
    ring
  have apply_single_index : deriv (moebius_transform a b c d) =ᶠ[𝓝 z] fun w ↦ δ / ((c : ℂ) * w + d) ^ 2 := by
    filter_upwards [ev] with w hw using (h1 w hw).deriv
  have E2 : deriv (fun w : ℂ ↦ δ / ((c : ℂ) * w + d) ^ 2) =ᶠ[𝓝 z]
      fun w ↦ -2 * c * δ / ((c : ℂ) * w + d) ^ 3 := by
    filter_upwards [ev] with w hw using (h2 w hw).deriv
  rw [apply_single_index.eq_of_nhds, apply_single_index.deriv_eq, (h2 z hz).deriv, (apply_single_index.deriv.trans E2).deriv_eq, (h3 z hz).deriv]
  field_simp
  ring

private lemma mobius_transform_imaginary_part (a b c d : ℤ) (z : ℂ) :
    (moebius_transform a b c d z).im = ((a : ℝ) * d - b * c) * z.im / Complex.normSq (c * z + d) := by
  simp only [moebius_transform, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.intCast_re, Complex.intCast_im]
  ring

private lemma j_invariant_coefficient_relation {x y d1 d2 d3 e1 e2 eval_rename_sum_inr_eq_aeval_map m1 double_poly_map implication_chain_3 p1 p2 two_pow_le_ack_three : ℂ}
    (r1 : p1 * d1 = e1 * m1) (r2 : p2 * d1 ^ 2 + p1 * d2 = e2 * m1 ^ 2 + e1 * double_poly_map)
    (real_inequality_convexity : two_pow_le_ack_three * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3 =
      eval_rename_sum_inr_eq_aeval_map * m1 ^ 3 + 3 * e2 * m1 * double_poly_map + e1 * implication_chain_3)
    (s1 : (2 * d1 * d3 - 3 * d2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2) +
      d1 ^ 4 * (x ^ 2 - 1968 * x + 2654208) = 0)
    (s2 : (2 * e1 * eval_rename_sum_inr_eq_aeval_map - 3 * e2 ^ 2) * (y ^ 2 * (y - 1728) ^ 2) +
      e1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) = 0)
    (reduction_maps_element_into_image : 2 * m1 * implication_chain_3 - 3 * double_poly_map ^ 2 = 0) (hd : d1 ≠ 0) :
    (2 * p1 * two_pow_le_ack_three - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2) = 0 := by
  have key : ((2 * p1 * two_pow_le_ack_three - 3 * p2 ^ 2) * (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      p1 ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) -
      p1 ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)) * d1 ^ 4 = 0 := by
    linear_combination (m1 ^ 4 * (x ^ 2 * (x - 1728) ^ 2)) * s2 +
      (e1 ^ 2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2)) * reduction_maps_element_into_image -
      (p1 ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) * s1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
          (two_pow_le_ack_three * d1 ^ 3 + 3 * p2 * d1 * d2 + p1 * d3) +
        (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) *
          ((p1 * d1) ^ 3 + (p1 * d1) ^ 2 * (e1 * m1) + (p1 * d1) * (e1 * m1) ^ 2 +
            (e1 * m1) ^ 3)) * r1 +
      (2 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) * (e1 * m1)) * real_inequality_convexity -
      (3 * (x ^ 2 * (x - 1728) ^ 2) * (y ^ 2 * (y - 1728) ^ 2) *
        ((p2 * d1 ^ 2 + p1 * d2) + (e2 * m1 ^ 2 + e1 * double_poly_map))) * r2
  exact (mul_eq_zero.mp key).resolve_right (pow_ne_zero 4 hd)

theorem j_invariant_analytic_vanishing {j₀ : ℂ} {ψ : ℂ → ℂ} {τ₀ : ℂ} {a b c d : ℤ}
    (h_tau0_nonneg : 0 < τ₀.im) (det_bound_divisibility : 0 < a * d - b * c) (hj : j_invariant_valuation_height_bounds_5 τ₀ = j₀)
    (hψ : AnalyticAt ℂ ψ 0)
    (hrel : ∀ᶠ τ in 𝓝 τ₀, j_invariant_valuation_height_bounds_5 (moebius_transform a b c d τ) = j₀ + ψ (j_invariant_valuation_height_bounds_5 τ - j₀))
    (hnc : ∀ᶠ τ in 𝓝[≠] τ₀, j_invariant_valuation_height_bounds_5 τ ≠ j₀) :
    ∀ᶠ s in 𝓝 0, monodromy_constraint_expression j₀ ψ s = 0 := by
  have h_vanishes_2 : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hcd : (c : ℂ) * τ₀ + d ≠ 0 := by
    intro h
    have hasFDeriv_im_of_hasDerivAt := congrArg Complex.im h
    have hasFDeriv_re_of_hasDerivAt := congrArg Complex.re h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.add_re, Complex.mul_re, Complex.zero_im, Complex.zero_re] at hasFDeriv_im_of_hasDerivAt hasFDeriv_re_of_hasDerivAt
    have hc : (c : ℝ) = 0 := by
      have : (c : ℝ) * τ₀.im = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right h_tau0_nonneg.ne'
    have hd : (d : ℝ) = 0 := by rw [hc] at hasFDeriv_re_of_hasDerivAt; linarith
    have hc' : c = 0 := by exact_mod_cast hc
    have hd' : d = 0 := by exact_mod_cast hd
    simp [hc', hd'] at det_bound_divisibility
  have h_im_positive : 0 < (moebius_transform a b c d τ₀).im := by
    rw [mobius_transform_imaginary_part]
    have hdet' : (0 : ℝ) < (a : ℝ) * d - b * c := by exact_mod_cast det_bound_divisibility
    exact div_pos (mul_pos hdet' h_tau0_nonneg) (Complex.normSq_pos.mpr hcd)
  have h_analytic_at_5 : ∀ w : ℂ, (c : ℂ) * w + d ≠ 0 → AnalyticAt ℂ (moebius_transform a b c d) w := fun w hw ↦ by
    unfold moebius_transform
    exact (by fun_prop : AnalyticAt ℂ (fun τ : ℂ ↦ (a : ℂ) * τ + b) w).div (by fun_prop) hw
  have moebius_cont_at : ContinuousAt (moebius_transform a b c d) τ₀ := (h_analytic_at_5 τ₀ hcd).continuousAt
  have fourier_parity : ∀ᶠ w in 𝓝 τ₀, 0 < w.im := h_vanishes_2.mem_nhds h_tau0_nonneg
  have implies_euclidean_plane : ∀ᶠ w in 𝓝 τ₀, 0 < (moebius_transform a b c d w).im := moebius_cont_at.eventually (h_vanishes_2.mem_nhds h_im_positive)
  have lie_adj_intertwining : ∀ᶠ w in 𝓝 τ₀, (c : ℂ) * w + d ≠ 0 :=
    (by fun_prop : ContinuousAt (fun w : ℂ ↦ (c : ℂ) * w + d) τ₀).eventually_ne hcd
  have h_j_invariant_analytic := j_invariant_analytic h_tau0_nonneg
  have tendsto_j_inv : Tendsto (fun w ↦ j_invariant_valuation_height_bounds_5 w - j₀) (𝓝 τ₀) (𝓝 0) := by
    have : ContinuousAt (fun w ↦ j_invariant_valuation_height_bounds_5 w - j₀) τ₀ :=
      h_j_invariant_analytic.continuousAt.sub continuousAt_const
    simpa [hj] using this.tendsto
  have weight_decomp_proximity : ∀ᶠ w in 𝓝 τ₀, AnalyticAt ℂ ψ (j_invariant_valuation_height_bounds_5 w - j₀) :=
    tendsto_j_inv.eventually hψ.eventually_analyticAt
  have moller_column_decomposition : ∀ᶠ w in 𝓝[≠] τ₀, deriv j_invariant_valuation_height_bounds_5 w ≠ 0 := by
    rcases h_j_invariant_analytic.deriv.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and fourier_parity)
      have hconst : ∀ x ∈ Metric.ball τ₀ ε, j_invariant_valuation_height_bounds_5 x = j₀ := fun x hx ↦ by
        rw [← hj]
        exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball τ₀ ε).isPreconnected
          (fun w hw ↦ (j_invariant_analytic (hball w hw).2).differentiableAt
            |>.differentiableWithinAt) (fun w hw ↦ (hball w hw).1) hx (Metric.mem_ball_self hε)
      obtain ⟨x, hx1, hx2⟩ :=
        (hnc.and (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds τ₀ hε))).exists
      exact hx1 (hconst x hx2)
    · exact h
  have log_bound : ∀ᶠ τ in 𝓝[≠] τ₀, monodromy_constraint_expression j₀ ψ (j_invariant_valuation_height_bounds_5 τ - j₀) = 0 := by
    have homogeneous_form_eval_diophantine_approximation_main_2 := (fourier_parity.and (implies_euclidean_plane.and (lie_adj_intertwining.and (weight_decomp_proximity.and hrel)))).eventually_nhds
    filter_upwards [nhdsWithin_le_nhds homogeneous_form_eval_diophantine_approximation_main_2, moller_column_decomposition] with τ hτ hd
    obtain ⟨h_im_eq, h_one_le_pow_2, h_dual_deriv, -, closure_bound⟩ := hτ.self_of_nhds
    have hgs : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (fun w ↦ j_invariant_valuation_height_bounds_5 w - j₀) w :=
      hτ.mono fun w hw ↦ (j_invariant_analytic hw.1).sub analyticAt_const
    have bilinear_form_sub_left : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ ψ ((fun w ↦ j_invariant_valuation_height_bounds_5 w - j₀) w) :=
      hτ.mono fun w hw ↦ hw.2.2.2.1
    have h_vec_mul_zero_2 : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ (moebius_transform a b c d) w :=
      hτ.mono fun w hw ↦ h_analytic_at_5 w hw.2.2.1
    have hfM : ∀ᶠ w in 𝓝 τ, AnalyticAt ℂ j_invariant_valuation_height_bounds_5 (moebius_transform a b c d w) :=
      hτ.mono fun w hw ↦ j_invariant_analytic hw.2.1
    obtain ⟨c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := chain_rule_derivatives_up_to_third hgs bilinear_form_sub_left
    obtain ⟨ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := chain_rule_derivatives_up_to_third h_vec_mul_zero_2 hfM
    have theorem_aux : deriv (fun w ↦ j_invariant_valuation_height_bounds_5 w - j₀) = deriv j_invariant_valuation_height_bounds_5 :=
      funext fun x ↦ deriv_sub_const j₀
    have hD : deriv (fun w ↦ (j_invariant_valuation_height_bounds_5 ∘ moebius_transform a b c d) w - j₀) =
        deriv (j_invariant_valuation_height_bounds_5 ∘ moebius_transform a b c d) := funext fun x ↦ deriv_sub_const j₀
    have hE : (ψ ∘ fun w ↦ j_invariant_valuation_height_bounds_5 w - j₀) =ᶠ[𝓝 τ]
        fun w ↦ (j_invariant_valuation_height_bounds_5 ∘ moebius_transform a b c d) w - j₀ :=
      hτ.mono fun w hw ↦ by
        simp only [Function.comp_apply, hw.2.2.2.2]
        ring
    have q_bracket_bound := hE.deriv_eq
    have pm_identity := hE.deriv.deriv_eq
    have ev_negation_identity := hE.deriv.deriv.deriv_eq
    rw [hD] at q_bracket_bound pm_identity ev_negation_identity
    rw [theorem_aux] at c1 c2 matrix_divisibility_implies_subspace_preservation
    have hx : j₀ + (j_invariant_valuation_height_bounds_5 τ - j₀) = j_invariant_valuation_height_bounds_5 τ := by ring
    have S1 := differential_equation_j h_im_eq
    have kth_power_subalgebra_galois_action := differential_equation_j h_one_le_pow_2
    have reduction_maps_element_into_image := mobius_transform_Schwarzian_vanishes (a := a) (b := b) h_dual_deriv
    unfold monodromy_constraint_expression
    rw [hx, ← closure_bound]
    exact j_invariant_coefficient_relation (c1.symm.trans (q_bracket_bound.trans ceiling_quotient_formula)) (c2.symm.trans (pm_identity.trans degree_formula_local_embedding_approximation))
      (matrix_divisibility_implies_subspace_preservation.symm.trans (ev_negation_identity.trans unit_shift_lemma)) S1 kth_power_subalgebra_galois_action reduction_maps_element_into_image hd
  have han : AnalyticAt ℂ (monodromy_constraint_expression j₀ ψ) 0 := by
    have h1 := hψ.deriv
    have h2 := h1.deriv
    have h3 := h2.deriv
    unfold monodromy_constraint_expression
    fun_prop
  rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact h
  · exfalso
    have ht : Tendsto (fun w ↦ j_invariant_valuation_height_bounds_5 w - j₀) (𝓝[≠] τ₀) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_j_inv.mono_left nhdsWithin_le_nhds)
        (hnc.mono fun w hw ↦ sub_ne_zero.mpr hw)
    obtain ⟨τ, h1, h2⟩ := ((ht.eventually h).and log_bound).exists
    exact h1 h2

end valuation_height_bounds_4
