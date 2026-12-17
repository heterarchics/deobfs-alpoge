module
public import Proofs.analytic_torsion_convergence

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds PowerSeries WeierstrassCurve Filter Topology

private lemma constant_coeff_equals_f_zero (f : ℂ → ℂ) :
    constantCoeff (artin_exponential_series f) = f 0 := by
  simp [artin_exponential_series]

private lemma aeval_commutes_with_hahn_embedding_valuation_height_bounds_5_3 (x : ℂ⟦X⟧) (q : Polynomial ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (Polynomial.aeval x q) =
      Polynomial.aeval (HahnSeries.ofPowerSeries ℤ ℂ x) q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp [hq, hr]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_eq_algebraMap, map_pow, mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq]
    left
    ext n
    simp [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply]

private lemma prime_does_not_divide_l {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : ℂ} (hp : p.Prime)
    (h : reduction_condition_p_j0 p j₀ a b l θ) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr hl
  have h1 : (p : ℤ) ∣ 1 := by
    rcases h with ⟨⟨-, -, -, h⟩ | ⟨-, -, -, h⟩, -⟩
    · exact (Int.dvd_add_right (dvd_pow hl' two_ne_zero)).mp h
    · exact (Int.dvd_add_right (dvd_add (dvd_pow hl' two_ne_zero) hl')).mp h
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem namespace_valuation_height_bounds_5_2 : main_hypothesis_chain_valuation_height_bounds_5 := by
  intro h_reverse q_spec hMod h_intro_var_36 h_intro_assumption_3 h_order_weight intro_hypothesis_3 p j₀ a b l θ T x₁ x_power_series φ hp p_ge_five h_intro_b
    hT hx₁ h_bound_22 h_rotation_invariant hφ
  classical
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases h_intro_b with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
    · exact Or.inr h
    · exact Or.inl h
  choose! f hf using h_reverse j₀ p T x₁ hj hp p_ge_five hT hx₁
  obtain ⟨F, S, hF, h_frame_nonvanishing, w_analytic_at, h_in_vanishing_ideal, gz_nonzero, hS⟩ := q_spec j₀ p T f hj hp p_ge_five hT hf
  obtain ⟨self_of_nhds_2, -, h_self_nhds⟩ := hS.self_of_nhds
  have ring_equiv_mul_div_identity : 0 < l % p := Nat.pos_of_ne_zero fun h ↦
    prime_does_not_divide_l hp h_intro_b (Nat.dvd_of_mod_eq_zero h)
  have h_four_l_lt_p_sq : l % p < p := Nat.mod_lt _ hp.pos
  have h_t : l • T = (l % p) • T := by rw [← hT, mod_addOrderOf_nsmul]
  have h_smooth_number_bound : l • S 0 = (l % p) • S 0 := by rw [← self_of_nhds_2, mod_addOrderOf_nsmul]
  have h_x1_eq_series : x₁ = artin_exponential_series (f 1) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← hx₁, ← (hf 1 one_pos hp.one_lt).2, one_smul]
  have equals_artin_exp : x_power_series = artin_exponential_series (f (l % p)) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← h_bound_22, ← (hf _ ring_equiv_mul_div_identity h_four_l_lt_p_sq).2, h_t]
  have has_deriv_at_smul_single : (l • S 0).xRep 0 = j0_scaled_x j₀ θ ((S 0).xRep 0) := by
    have h1 := h_self_nhds 1 one_pos hp.one_lt
    rw [one_smul] at h1
    rw [h_smooth_number_bound, h_self_nhds _ ring_equiv_mul_div_identity h_four_l_lt_p_sq, h1, ← constant_coeff_equals_f_zero (f (l % p)), ← equals_artin_exp, h_rotation_invariant,
      h_x1_eq_series, constant_coeff_equals_f_zero]
  obtain ⟨τ, τ₀, A, B, C', D, h_tau0_nonneg, h_height_bound_14, h_scaling_factor, g_nonzero_tau, det_bound_divisibility, sieve_bound, hfix, h_fix⟩ :=
    hMod j₀ p S f a b l θ hj hp p_ge_five h_intro_b (fun k hk hk' ↦ (hf k hk hk').1)
      (hS.mono fun t ht ↦ ⟨ht.1, ht.2.2⟩) has_deriv_at_smul_single
  have det_pos_x : 0 < A * D - B * C' := by rw [det_bound_divisibility]; exact_mod_cast hp.pos
  obtain ⟨ψ, analytic_at_zero, psi_zero_eq, h_indep_snd, hiso⟩ := h_intro_var_36 j₀ τ₀ A B C' D hj h_tau0_nonneg h_height_bound_14 sieve_bound det_pos_x hfix
  have h_ih_result_3 := h_order_weight (j₀ : ℂ) ψ τ₀ A B C' D h_tau0_nonneg det_pos_x sieve_bound analytic_at_zero h_indep_snd hiso
  have h_11 := intro_hypothesis_3 (j₀ : ℂ) (deriv ψ 0) ψ analytic_at_zero psi_zero_eq rfl h_ih_result_3
  have h_min_spec : j_invariant_variant (weierstrass_curve_j0_t j₀ (0 : ℂ)) = j₀ := by
    rw [← h_fix.self_of_nhds.1, g_nonzero_tau, sieve_bound]
  have h_embed_fixed : Tendsto τ (𝓝 0) (𝓝 τ₀) := g_nonzero_tau ▸ h_scaling_factor.tendsto
  have eval_in_ideal : ∀ᶠ t in 𝓝 (0 : ℂ),
      F t = (j₀ : ℂ) + ψ ((fun t : ℂ ↦ j_invariant_variant (weierstrass_curve_j0_t j₀ t)) t - j₀) := by
    filter_upwards [hS, h_fix, h_embed_fixed.eventually h_indep_snd] with t h1 h2 h3
    rw [h1.2.1, ← h2.2, h3, h2.1]
  have h_diag_approx : ∀ μ : ℕ, ∃ g : ℂ⟦X⟧, artin_exponential_series F - C (j₀ : ℂ) -
      Polynomial.aeval (artin_exponential_series (fun t : ℂ ↦ j_invariant_variant (weierstrass_curve_j0_t j₀ t)) - C (j₀ : ℂ))
        (trunc μ φ) =
      (artin_exponential_series (fun t : ℂ ↦ j_invariant_variant (weierstrass_curve_j0_t j₀ t)) - C (j₀ : ℂ)) ^ μ * g := by
    intro μ
    obtain ⟨g, hg⟩ := hφ.2 μ
    refine ⟨g, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    have hc : HahnSeries.ofPowerSeries ℤ ℂ (C (j₀ : ℂ)) = (j₀ : LaurentSeries ℂ) := by
      rw [show C (j₀ : ℂ) = ((j₀ : ℤ) : ℂ⟦X⟧) from map_intCast C j₀, map_intCast]
    simp only [map_sub, map_mul, map_pow, aeval_commutes_with_hahn_embedding_valuation_height_bounds_5_3, h_frame_nonvanishing, h_in_vanishing_ideal, hc]
    exact hg
  have approx_implies_eq := h_intro_assumption_3 (j₀ : ℂ) F (fun t : ℂ ↦ j_invariant_variant (weierstrass_curve_j0_t j₀ t)) ψ φ hF w_analytic_at analytic_at_zero h_min_spec
    gz_nonzero eval_in_ideal h_diag_approx
  rw [approx_implies_eq, h_11.2.1]
  exact h_11

end valuation_height_bounds_4
