import Proofs.matrix_gramian_commutator
set_option autoImplicit false

noncomputable section

open Filter Topology

namespace derivation_frame_existence.spectral_sl2_analytic.analytic_log_bound

theorem max_valuation {g : ℂ → ℂ} {t : ℂ} {κ C : ℝ} (a : AnalyticAt ℂ g t) (h : ∀ᶠ s in 𝓝 t, (g s).re + κ * ‖s - t‖ ^ 2 - C * ‖s - t‖ ^ 3 ≤ (g t).re) : κ ≤ 0 := by
  refine not_lt.1 fun kappa_witness => ?_
  have c : ContinuousAt (fun s => C * ‖s - t‖) t := by fun_prop
  have u : ∀ᶠ s in 𝓝 t, (g s).re + κ / 2 * ‖s - t‖ ^ 2 ≤ (g t).re := by
    filter_upwards [h, c.eventually_lt (g := fun _ => κ / 2) continuousAt_const (by simpa using kappa_witness)] with s p q
    nlinarith [mul_le_mul_of_nonneg_right q.le (sq_nonneg ‖s - t‖)]
  have v := Complex.norm_eventually_eq_of_isLocalMax (f := fun s => Complex.exp (g s)) (a.cexp.eventually_analyticAt.mono fun s p => p.differentiableAt)
    (u.mono fun s p => by
      simp only [Function.comp_apply, Complex.norm_exp, Real.exp_le_exp]
      exact (le_add_of_nonneg_right (by positivity)).trans p)
  obtain ⟨s, ⟨p, q⟩, n⟩ := (((u.and v).filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))).and self_mem_nhdsWithin).exists
  rw [Complex.norm_exp, Complex.norm_exp, Real.exp_eq_exp] at q
  have := mul_pos (half_pos kappa_witness) (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 n)) 2)
  linarith

theorem norm_identity_rho_minus_conj_u (ρ : ℝ) (a u : ℂ) : ‖ρ - starRingEnd ℂ a * u‖ ^ 2 = (ρ - ‖u‖ ^ 2) * (ρ - ‖a‖ ^ 2) + ρ * ‖u - a‖ ^ 2 := by
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem field_sum_sq_bound (t₀ t : ℂ) {ρ : ℝ} (product_triple_homomorphism : 0 ≤ ρ) (norm_quotient_bound : 0 < ρ - ‖t - t₀‖ ^ 2) : ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t ∧ (g t).re = 2 * Real.log (ρ - ‖t - t₀‖ ^ 2) ∧
    ∀ᶠ s in 𝓝 t, 0 < ρ - ‖s - t₀‖ ^ 2 ∧ (g s).re + -(2 * ρ / (ρ - ‖t - t₀‖ ^ 2) ^ 2) * ‖s - t‖ ^ 2 - C * ‖s - t‖ ^ 3 ≤ 2 * Real.log (ρ - ‖s - t₀‖ ^ 2) := by
  have e : ρ - starRingEnd ℂ (t - t₀) * (t - t₀) = (ρ - ‖t - t₀‖ ^ 2 : ℝ) := by rw [Complex.conj_mul']; push_cast; rfl
  have i := fun s => norm_identity_rho_minus_conj_u ρ (t - t₀) (s - t₀)
  have d : DifferentiableAt ℝ (fun s : ℂ => ρ - ‖s - t₀‖ ^ 2) t := ((differentiableAt_id.sub_const t₀).norm_sq ℝ).const_sub ρ
  have p := continuousAt_const.eventually_lt d.continuousAt norm_quotient_bound
  obtain ⟨C, b⟩ := (((d.mul_const (ρ - ‖t - t₀‖ ^ 2)).inv (mul_pos norm_quotient_bound norm_quotient_bound).ne').const_mul ρ).isBigO_sub.bound
  simp only [Pi.inv_apply] at b
  generalize ρ - ‖t - t₀‖ ^ 2 = D at *
  have r : ∀ w : ℂ, (4 * Complex.log w - 2 * (Real.log D : ℝ)).re = 4 * Real.log ‖w‖ - 2 * Real.log D := fun w => by simp [Complex.log_re, -Complex.ofReal_log]
  refine ⟨fun s => 4 * Complex.log (ρ - starRingEnd ℂ (t - t₀) * (s - t₀)) - 2 * (Real.log D : ℝ), 2 * C,
    (analyticAt_const.mul (AnalyticAt.clog (by fun_prop) (by rw [e]; exact Complex.ofReal_mem_slitPlane.2 norm_quotient_bound))).sub analyticAt_const, ?_, ?_⟩
  · rw [r, e, Complex.norm_real, Real.norm_of_nonneg norm_quotient_bound.le]
    ring
  · filter_upwards [p, b] with s mu_prime_at_base l
    have j := i s
    rw [sub_sub_sub_cancel_right] at j
    rw [r]
    generalize ρ - ‖s - t₀‖ ^ 2 = E at *
    generalize ‖s - t‖ = h at *
    have m := mul_pos mu_prime_at_base norm_quotient_bound
    have k : Real.log (E * D + ρ * h ^ 2) ≤ Real.log E + Real.log D + ρ * (E * D)⁻¹ * h ^ 2 := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_add, Real.exp_log mu_prime_at_base, Real.exp_log norm_quotient_bound]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) m.le)
      field_simp
      ring
    rw [← j, Real.log_pow] at k
    have := mul_le_mul_of_nonneg_right ((le_abs_self _).trans l) (sq_nonneg h)
    rw [div_eq_mul_inv, sq D]
    push_cast at k
    exact ⟨mu_prime_at_base, by nlinarith⟩

end derivation_frame_existence.spectral_sl2_analytic.analytic_log_bound

namespace derivation_frame_existence.spectral_sl2_analytic

theorem subharmonic_axioms_hold : subharmonic_axioms := by
  refine ⟨fun Ψ W t κ κ' ⟨g, C, a, e, h⟩ ⟨g', C', a', e', h'⟩ => ⟨g + g', C + C', a.add a', ?_, (h.and h').mono fun s p => ?_⟩,
    fun Ψ t κ ⟨g, C, a, e, h⟩ m => analytic_log_bound.max_valuation (C := C) a ((h.and m).mono fun s p => Real.exp_le_exp.1 (p.1.trans (p.2.trans e.ge))), fun t₀ t R l => ?_⟩
  · rw [Pi.add_apply, Complex.add_re, Real.exp_add, e, e']
  · refine le_trans (le_of_eq ?_) (mul_le_mul p.1 p.2 (Real.exp_nonneg _) ((Real.exp_nonneg _).trans p.1))
    rw [← Real.exp_add, Pi.add_apply, Complex.add_re]
    exact congrArg _ (by ring)
  · have norm_quotient_bound := sub_pos.2 (pow_lt_pow_left₀ l (norm_nonneg _) two_ne_zero)
    have x : ∀ E : ℝ, 0 < E → Real.exp (2 * Real.log E) = E ^ 2 := fun E p => by rw [two_mul, Real.exp_add, Real.exp_log p, sq]
    obtain ⟨g, C, a, e, h⟩ := analytic_log_bound.field_sum_sq_bound t₀ t (sq_nonneg R) norm_quotient_bound
    exact ⟨g, C, a, (congrArg _ e).trans (x _ norm_quotient_bound), h.mono fun s p => (Real.exp_le_exp.2 p.2).trans_eq (x _ p.1)⟩

end derivation_frame_existence.spectral_sl2_analytic
