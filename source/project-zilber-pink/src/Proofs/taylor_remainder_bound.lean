import Mathlib
import Proofs.abc_approximation_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.A.abc_covering_taylor

open Complex Metric Filter Topology

theorem taylor_coefficient_bound_abc_covering_taylor (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (l : ℕ) :
    ‖abc_analytic_foundation.embed_right_real l f ζ‖ * ρ ^ l ≤ M := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ hf
    (fun z hz => hM z (sphere_subset_closedBall hz))
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have rho_witness : 0 < ρ ^ l := pow_pos hρ l
  rw [le_div_iff₀ rho_witness] at h
  have e1 : ‖abc_analytic_foundation.embed_right_real l f ζ‖ = (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ := by
    rw [abc_analytic_foundation.embed_right_real, norm_smul, norm_inv, Complex.norm_natCast]
  rw [e1]
  calc (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ * ρ ^ l
      = (l.factorial : ℝ)⁻¹ * (‖iteratedDeriv l f ζ‖ * ρ ^ l) := by ring
    _ ≤ (l.factorial : ℝ)⁻¹ * (l.factorial * M) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hfac.le)
    _ = M := by field_simp

theorem taylor_remainder_bound_abc_covering_taylor (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (n : ℕ) (t : ℂ)
    (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ‖f t - ∑ j ∈ Finset.range n, abc_analytic_foundation.embed_right_real j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n := by
  have product_valuation_bound_relation_valuation_construction : t ∈ ball ζ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn product_valuation_bound_relation_valuation_construction
  have hs' : HasSum (fun j : ℕ => abc_analytic_foundation.embed_right_real j f ζ * (t - ζ) ^ j) (f t) := by
    have e : (fun j : ℕ => abc_analytic_foundation.embed_right_real j f ζ * (t - ζ) ^ j) =
        (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t - ζ) ^ n • iteratedDeriv n f ζ) := by
      funext j
      rw [abc_analytic_foundation.embed_right_real, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact hs
  have htail := (hasSum_nat_add_iff' n).mpr hs'
  have omega1_relation : 0 ≤ M := (norm_nonneg _).trans (hM ζ (mem_closedBall_self hρ.le))
  generalize h_sigma_over_sqrt_m : ‖t - ζ‖ = s at ht ⊢
  have hs0 : 0 ≤ s := h_sigma_over_sqrt_m ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hg : HasSum (fun j : ℕ => M * (s / ρ) ^ n * (s / ρ) ^ j) (M * (s / ρ) ^ n * (1 - s / ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (M * (s / ρ) ^ n)
  have hb : ∀ j : ℕ, ‖abc_analytic_foundation.embed_right_real (j + n) f ζ * (t - ζ) ^ (j + n)‖ ≤ M * (s / ρ) ^ n * (s / ρ) ^ j := by
    intro j
    have hc := taylor_coefficient_bound_abc_covering_taylor f ζ ρ M hρ hf hM (j + n)
    have padic_norm_le_one : 0 < ρ ^ (j + n) := pow_pos hρ _
    have e2 : s ^ (j + n) = (s / ρ) ^ (j + n) * ρ ^ (j + n) := by
      rw [div_pow, div_mul_cancel₀ _ padic_norm_le_one.ne']
    rw [norm_mul, norm_pow, h_sigma_over_sqrt_m, e2]
    calc ‖abc_analytic_foundation.embed_right_real (j + n) f ζ‖ * ((s / ρ) ^ (j + n) * ρ ^ (j + n))
        = (s / ρ) ^ (j + n) * (‖abc_analytic_foundation.embed_right_real (j + n) f ζ‖ * ρ ^ (j + n)) := by ring
      _ ≤ (s / ρ) ^ (j + n) * M := mul_le_mul_of_nonneg_left hc (pow_nonneg hx0 _)
      _ = M * (s / ρ) ^ n * (s / ρ) ^ j := by rw [pow_add]; ring
  have hle := htail.norm_le_of_bounded hg hb
  have h2 : (1 - s / ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  calc _ ≤ M * (s / ρ) ^ n * (1 - s / ρ)⁻¹ := hle
    _ ≤ M * (s / ρ) ^ n * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg omega1_relation (pow_nonneg hx0 n))
    _ = 2 * M * (s / ρ) ^ n := by ring

theorem taylor_approximation_with_derivative_bound (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) (hρ : 0 < ρ) (rank_bound_inequality_2 : abc_analytic_foundation.A.rank_bound_inequality μ κ ρ f ζ)
    (t : ℂ) (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), abc_analytic_foundation.embed_right_real j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖abc_analytic_foundation.embed_right_real l f ζ‖ * ‖t - ζ‖ ^ l) := by
  obtain ⟨hκ, hdiff, l, twelve_sum_le_mu, -, hbound⟩ := rank_bound_inequality_2
  refine ⟨l, twelve_sum_le_mu, ?_⟩
  have h_diff_cont : DiffContOnCl ℂ f (ball ζ ρ) :=
    (hdiff.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))).diffContOnCl
  have h := taylor_remainder_bound_abc_covering_taylor f ζ ρ (κ * ‖abc_analytic_foundation.embed_right_real l f ζ‖ * ρ ^ l) hρ h_diff_cont hbound (μ + 1) t ht
  refine h.trans ?_
  generalize h_sigma_over_sqrt_m : ‖t - ζ‖ = s at ht ⊢
  have h_poly_coeff_nonneg := norm_nonneg (abc_analytic_foundation.embed_right_real l f ζ)
  generalize ‖abc_analytic_foundation.embed_right_real l f ζ‖ = A at h_poly_coeff_nonneg ⊢
  have hs0 : 0 ≤ s := h_sigma_over_sqrt_m ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]
    linarith
  have h_nonneg_expression : 0 ≤ κ := by linarith
  have house_pow_le_pow_house : (s / ρ) ^ (μ + 1) ≤ (s / ρ) ^ (l + 1) :=
    pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hnn : 0 ≤ 2 * (κ * A * ρ ^ l) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_nonneg_expression h_poly_coeff_nonneg) (pow_nonneg hρ.le l))
  calc 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (μ + 1) ≤ 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (l + 1) :=
        mul_le_mul_of_nonneg_left house_pow_le_pow_house hnn
    _ = 2 * κ * (s / ρ) * (A * s ^ l) := by
        rw [pow_succ, div_pow]
        field_simp

theorem upper_half_plane_is_open_abc_covering_taylor : IsOpen abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := isOpen_lt continuous_const Complex.continuous_im

theorem upper_half_plane_is_preconnected_abc_covering_taylor : IsPreconnected abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem zero_set_countable_abc_covering_taylor (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) (p : ℂ)
    (hp : p ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical) (hfp : f p ≠ 0) : {u | u ∈ abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical ∧ f u = 0}.Countable := by
  have hA : AnalyticOnNhd ℂ f abc_analytic_foundation.bounded_coefficient_condition_bounded_growth_radical := hf.analyticOnNhd upper_half_plane_is_open_abc_covering_taylor
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
    rcases (hA x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero upper_half_plane_is_preconnected_abc_covering_taylor hx.1 h hp)
        hfp
    · exact h
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz h_z_eq
  by_contra kernel_nonzero
  exact hz kernel_nonzero h_z_eq.2

end abc_analytic_foundation.A.abc_covering_taylor

namespace abc_analytic_foundation.A

theorem taylor_coefficient_bound_alias : abc_analytic_foundation.A.taylor_coefficient_bound_abc_approximation_bounds := fun f ζ ρ M hρ hf hM l =>
  abc_covering_taylor.taylor_coefficient_bound_abc_covering_taylor f ζ ρ M hρ hf hM l

theorem taylor_remainder_bound_alias : abc_analytic_foundation.A.taylor_remainder_bound_abc_approximation_bounds := fun f ζ ρ M hρ hf hM n t ht =>
  abc_covering_taylor.taylor_remainder_bound_abc_covering_taylor f ζ ρ M hρ hf hM n t ht

theorem truncated_taylor_error_alias : abc_analytic_foundation.A.truncated_taylor_error := fun μ κ ρ f ζ hρ rank_bound_inequality_2 t ht =>
  abc_covering_taylor.taylor_approximation_with_derivative_bound μ κ ρ f ζ hρ rank_bound_inequality_2 t ht

theorem zero_set_countable_alias : abc_analytic_foundation.A.zero_set_countable_abc_approximation_bounds := fun f hf ⟨p, hp, hfp⟩ =>
  abc_covering_taylor.zero_set_countable_abc_covering_taylor f hf p hp hfp

end abc_analytic_foundation.A
