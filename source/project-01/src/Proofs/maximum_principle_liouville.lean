import Proofs.matrix_gramian_commutator
set_option autoImplicit false

noncomputable section
open Filter Topology
namespace derivation_frame_existence.spectral_sl2_analytic
namespace kth_power_subalgebra_galois_action
def W (a : ℂ) (δ ε : ℝ) (s : ℂ) : ℝ := Real.exp (δ * ‖s - a‖ ^ 2 - ε * Real.log ‖s - a‖)
theorem wt (a t : ℂ) (h : t ≠ a) (δ ε : ℝ) : ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t ∧ Real.exp (g t).re = W a δ ε t ∧
    ∀ᶠ s in 𝓝 t, Real.exp ((g s).re + δ * ‖s - t‖ ^ 2 - C * ‖s - t‖ ^ 3) ≤ W a δ ε s := by
  have u0 : t - a ≠ 0 := sub_ne_zero.2 h
  let g : ℂ → ℂ := fun s => (δ : ℂ) * (((‖t - a‖ ^ 2 : ℝ) : ℂ) + 2 * (starRingEnd ℂ (t - a) * (s - t))) - (ε : ℂ) * ((Real.log ‖t - a‖ : ℝ) + Complex.log ((s - a) / (t - a)))
  have e : ∀ s, s ≠ a → (g s).re + δ * ‖s - t‖ ^ 2 = δ * ‖s - a‖ ^ 2 - ε * Real.log ‖s - a‖ := fun s hs => by
    have e1 : ‖s - a‖ ^ 2 = ‖t - a‖ ^ 2 + (2 * (starRingEnd ℂ (t - a) * (s - t))).re + ‖s - t‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    simp only [g, Complex.sub_re, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.log_re]
    rw [norm_div, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hs)) (norm_ne_zero_iff.2 u0), e1]
    ring
  refine ⟨g, 0, ?_, ?_, (eventually_ne_nhds h).mono fun s hs => ?_⟩
  · have l : AnalyticAt ℂ (fun s => Complex.log ((s - a) / (t - a))) t :=
      AnalyticAt.clog (f := fun s => (s - a) / (t - a)) (by fun_prop (disch := exact u0)) (by rw [div_self u0]; exact Complex.one_mem_slitPlane)
    exact (analyticAt_const.mul (analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.sub analyticAt_const))))).sub
      (analyticAt_const.mul (analyticAt_const.add l))
  · rw [W, ← e t h]; simp
  · rw [W, ← e s hs, zero_mul, sub_zero]
theorem index_type_constructor (Ψ : ℂ → ℝ) (B : ℝ) (hc : Continuous Ψ) (hb : ∀ t, 0 ≤ Ψ t ∧ Ψ t ≤ B)
    (hm : ∀ a t δ ε, t ≠ a → 0 < Ψ t → IsLocalMax (fun s => Ψ s * W a δ ε s) t → δ ≤ 0) (a b : ℂ) : Ψ b ≤ Ψ a := by
  by_contra hlt
  obtain ⟨m, m1, rho_inv_mul_eq_one⟩ := exists_between (not_le.1 hlt)
  have m0 : 0 < m := (hb a).1.trans_lt m1
  have index_three : 0 < Ψ b := m0.trans rho_inv_mul_eq_one
  obtain ⟨ρ, product_triple_homomorphism, hρ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (hc.continuousAt.eventually_lt_const m1 : ∀ᶠ s in 𝓝 a, Ψ s < m)
  obtain ⟨β, hβ⟩ : ∃ β, β = ‖b - a‖ := ⟨_, rfl⟩
  have h_rho_lt_beta : ρ < β := by
    by_contra hh
    exact rho_inv_mul_eq_one.not_gt (hρ (mem_closedBall_iff_norm.2 (hβ ▸ not_lt.1 hh)))
  have h_beta_4 := product_triple_homomorphism.trans h_rho_lt_beta
  have l1 := Real.log_lt_log m0 rho_inv_mul_eq_one
  have sum_type_cardinality_bound := Real.log_lt_log product_triple_homomorphism h_rho_lt_beta
  have H1_pi_plus_terms_le_exp_T := Real.log_le_log index_three (hb b).2
  obtain ⟨ε, ε0, hε⟩ : ∃ ε > (0 : ℝ), ε * (Real.log β - Real.log ρ) < Real.log (Ψ b) - Real.log m := by
    refine ⟨(Real.log (Ψ b) - Real.log m) / 2 / (Real.log β - Real.log ρ), div_pos (by linarith) (by linarith), ?_⟩
    rw [div_mul_cancel₀ _ (by linarith)]; linarith
  obtain ⟨R, h_beta_le_r, hR⟩ : ∃ R, β ≤ R ∧ ε * Real.log R = ε * Real.log β + (2 + Real.log B - Real.log (Ψ b)) := by
    refine ⟨Real.exp (Real.log β + (2 + Real.log B - Real.log (Ψ b)) / ε), ?_, ?_⟩
    · rw [← Real.log_le_iff_le_exp h_beta_4]
      exact le_add_of_nonneg_right (div_nonneg (by linarith) ε0.le)
    · rw [Real.log_exp]; field_simp
  have cross_ratio_field := h_beta_4.trans_le h_beta_le_r
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > (0 : ℝ), δ * R ^ 2 = 1 := ⟨(R ^ 2)⁻¹, by positivity, inv_mul_cancel₀ (by positivity)⟩
  let A : Set ℂ := Metric.closedBall a R \ Metric.ball a ρ
  have A_j_le_F : ∀ s, s ∈ A ↔ ‖s - a‖ ≤ R ∧ ρ ≤ ‖s - a‖ := fun s => by simp [A, dist_eq_norm]
  have A_j_is_valid_bound : b ∈ A := (A_j_le_F b).2 ⟨hβ ▸ h_beta_le_r, hβ ▸ h_rho_lt_beta.le⟩
  have n1 : Continuous fun s : ℂ => ‖s - a‖ := by fun_prop
  obtain ⟨t, action_e_n_k_definable, ht⟩ := ((isCompact_closedBall a R).diff Metric.isOpen_ball : IsCompact A).exists_isMaxOn (f := fun s => Ψ s * W a δ ε s) ⟨b, A_j_is_valid_bound⟩
    (hc.continuousOn.mul (Real.continuous_exp.comp_continuousOn ((continuous_const.mul (n1.pow 2)).continuousOn.sub
      (continuousOn_const.mul (n1.continuousOn.log fun s hs => (product_triple_homomorphism.trans_le ((A_j_le_F s).1 hs).2).ne')))))
  have h1 : Ψ b * W a δ ε b ≤ Ψ t * W a δ ε t := ht A_j_is_valid_bound
  have t0 : 0 < Ψ t := (hb t).1.lt_of_ne fun h => by
    rw [← h, zero_mul] at h1
    exact (mul_pos index_three (Real.exp_pos _)).not_ge h1
  obtain ⟨t1, t2⟩ := (A_j_le_F t).1 action_e_n_k_definable
  rw [← Real.exp_log index_three, ← Real.exp_log t0, W, W, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, ← hβ] at h1
  rcases t1.eq_or_lt with t1 | t1
  · rw [t1] at h1
    have := Real.log_le_log t0 (hb t).2
    have : 0 ≤ δ * β ^ 2 := by positivity
    linarith
  rcases t2.eq_or_lt with t2 | t2
  · rw [← t2] at h1
    have := Real.log_lt_log t0 (hρ (mem_closedBall_iff_norm.2 t2.ge))
    have : δ * ρ ^ 2 ≤ δ * β ^ 2 := by gcongr
    linarith
  refine (hm a t δ ε (fun h => ?_) t0 (ht.isLocalMax ?_)).not_gt δ0
  · rw [h, sub_self, norm_zero] at t2; linarith
  · filter_upwards [n1.continuousAt.eventually_lt_const t1, n1.continuousAt.eventually_const_lt t2] with s h h'
    exact (A_j_le_F s).2 ⟨h.le, h'.le⟩
end kth_power_subalgebra_galois_action
theorem subharmonic_axioms_imply_liouville : subharmonic_axioms → Liouville := fun h Ψ B hc hb hs => by
  have := kth_power_subalgebra_galois_action.index_type_constructor Ψ B hc hb fun a t δ ε ta t0 lm => by
    have := h.2.1 _ t _ (h.1 Ψ (kth_power_subalgebra_galois_action.W a δ ε) t 0 δ (hs t t0) (kth_power_subalgebra_galois_action.wt a t ta δ ε)) lm
    rwa [zero_add] at this
  exact fun s t => le_antisymm (this t s) (this s t)
end derivation_frame_existence.spectral_sl2_analytic
