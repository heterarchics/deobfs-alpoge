import Mathlib
import Proofs.analytic_germ_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace abc_analytic_foundation.P

open Filter Topology

noncomputable section

namespace analytic_germ_fundamentals

def germ_of_analytic_at_zero (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : main_hypotheses_bundle_automorphic_transfer_framework_2 := ⟨((g : ℂ → ℂ) : germ_at_zero), g, hg, rfl⟩

theorem germ_of_analytic_eq_near_zero (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : of_Over_pair (germ_of_analytic_at_zero g hg) =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (representative_coeq (germ_of_analytic_at_zero g hg))

theorem germ_of_analytic_eval_at_zero (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : ev (germ_of_analytic_at_zero g hg) = g 0 := rfl

theorem eval_germ_eq_underlying_at_zero (f : main_hypotheses_bundle_automorphic_transfer_framework_2) : ev f = of_Over_pair f 0 := by
  show Germ.valueRingHom (f : germ_at_zero) = of_Over_pair f 0
  rw [← representative_coeq f]
  rfl

theorem tov_nonempty (f : main_hypotheses_bundle_automorphic_transfer_framework_2) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ of_Over_pair f =ᶠ[𝓝 0] g ∧ g 0 = ev f := by
  obtain ⟨g, hg, h⟩ := exists_analytic_representative f
  exact ⟨g, hg, h, by rw [eval_germ_eq_underlying_at_zero]; exact h.eq_of_nhds.symm⟩

theorem germ_eq_zero_of_vanishes_near_zero (f : main_hypotheses_bundle_automorphic_transfer_framework_2) (h : of_Over_pair f =ᶠ[𝓝 0] 0) : f = 0 := by
  apply Subtype.ext
  rw [← representative_coeq f]
  exact Germ.coe_eq.mpr h

theorem nonzero_germ_not_locally_zero (f : main_hypotheses_bundle_automorphic_transfer_framework_2) (hf : f ≠ 0) (g : ℂ → ℂ) (hg : of_Over_pair f =ᶠ[𝓝 0] g) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  intro hz
  apply hf
  apply germ_eq_zero_of_vanishes_near_zero
  filter_upwards [hg, hz] with s a b
  rw [Pi.zero_apply, a, b]

theorem germ_comp_pow_eq (e : ℕ+) (y : main_hypotheses_bundle_automorphic_transfer_framework_2) : of_Over_pair (sc_implies e y) =ᶠ[𝓝 0] fun s => of_Over_pair y (s ^ (e : ℕ)) := by
  apply Germ.coe_eq.mp
  rw [representative_coeq]
  show germ_pow_ring_hom e (y : germ_at_zero) = _
  rw [← representative_coeq y]
  rfl

theorem tendsto_pow_zero_analytic_germ_fundamentals (N : ℕ) (hN : N ≠ 0) : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 ((0 : ℂ) ^ N)) := (continuous_pow N).tendsto 0
  rwa [zero_pow hN] at h

theorem analyticAt_comp_pow (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun s => w (s ^ k)) 0 :=
  hw.comp_of_eq (analyticAt_id.pow k) (by simp [hk])

theorem posdef_matrix_cholesky (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧ ∀ s, w s ^ k = g s := by
  have key : ∀ s, (g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹)) ^ k = g s := by
    intro s
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hk, Complex.cpow_nat_inv_pow _ hk]
    field_simp
  refine ⟨fun s => g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹), ?_, ?_, key⟩
  · apply analyticAt_const.mul
    apply AnalyticAt.cpow (hg.div analyticAt_const h0) analyticAt_const
    show g 0 / g 0 ∈ Complex.slitPlane
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · intro hz
    apply h0
    rw [← key 0]
    simp only at hz
    rw [hz, zero_pow hk]

theorem analytic_kth_root_vanishing (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (k : ℕ)
    (hk : k ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧ ∀ᶠ s in 𝓝 0, y s ^ k = g (s ^ k) := by
  have hT := tendsto_pow_zero_analytic_germ_fundamentals k hk
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0
  · refine ⟨fun _ => 0, analyticAt_const, rfl, ?_⟩
    filter_upwards [hT.eventually hz] with s hs
    rw [hs, zero_pow hk]
  · obtain ⟨j, w, hw, hw0, h_approx_bound_19⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hj : j ≠ 0 := by
      rintro rfl
      have h1 := h_approx_bound_19.self_of_nhds
      rw [h0, sub_zero, pow_zero, one_smul] at h1
      exact hw0 h1.symm
    obtain ⟨r, hr, -, hrk⟩ := posdef_matrix_cholesky _ (analyticAt_comp_pow w hw k hk)
      (by simpa [zero_pow hk] using hw0) k hk
    refine ⟨fun s => s ^ j * r s, (analyticAt_id.pow j).mul hr, by simp [hj], ?_⟩
    filter_upwards [hT.eventually h_approx_bound_19] with s hs
    rw [hs, mul_pow, hrk s]
    simp only [sub_zero, smul_eq_mul]
    ring

theorem analytic_factorization_nonvanishing (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (kernel_nonzero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, h s = H s ^ n := by
  obtain ⟨n, u, hu, hu0, log_height_bound_8⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr kernel_nonzero
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := log_height_bound_8.self_of_nhds
    rw [h0, sub_zero, pow_zero, one_smul] at h1
    exact hu0 h1.symm
  obtain ⟨v, boolean_component_weight, cons_le_sum_pairs, v_none_eq_x⟩ := posdef_matrix_cholesky u hu hu0 n hn
  refine ⟨n, hn, fun s => s * v s, analyticAt_id.mul boolean_component_weight, by simp, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => s * v s) (1 * v 0 + 0 * deriv v 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul boolean_component_weight.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simpa using cons_le_sum_pairs
  · filter_upwards [log_height_bound_8] with s hs
    rw [hs, mul_pow, v_none_eq_x s]
    simp only [sub_zero, smul_eq_mul]

theorem orthogonal_matrix_property (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (hd : deriv H 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∀ᶠ s in 𝓝 0, H (G s) = s := by
  have hA := hH.analyticAt_localInverse hd
  have hI : hH.hasStrictDerivAt.localInverse H (deriv H 0) 0 hd (H 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hR := hH.hasStrictDerivAt.eventually_right_inverse hd
  rw [h0] at hA hI hR
  exact ⟨_, hA, hI, hR⟩

theorem analytic_division_by_another (h g : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0) (h0 : h 0 = 0)
    (g_at_base : g 0 = 0) (kernel_nonzero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ m : ℕ+, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, h (ψ s) = g (s ^ (m : ℕ)) := by
  obtain ⟨n, hn, H, hH, h_alg_indep_apply, h_diff_on_ball_4, conductor_discriminant_bound_height_and_lattice_definitions⟩ := analytic_factorization_nonvanishing h hh h0 kernel_nonzero
  obtain ⟨G, hG, h_min_spec, hHG⟩ := orthogonal_matrix_property H hH h_alg_indep_apply h_diff_on_ball_4
  obtain ⟨y, hy, hy0, h_y_pow_ne_zero⟩ := analytic_kth_root_vanishing g hg g_at_base n hn
  have h_g_exists : AnalyticAt ℂ (fun s => G (y s)) 0 := hG.comp_of_eq hy hy0
  have h_g_y0_eq_zero : G (y 0) = 0 := by rw [hy0, h_min_spec]
  refine ⟨⟨n, Nat.pos_of_ne_zero hn⟩, fun s => G (y s), h_g_exists, h_g_y0_eq_zero, ?_⟩
  have hyT : Tendsto y (𝓝 0) (𝓝 0) := by
    have h1 := hy.continuousAt.tendsto
    rwa [hy0] at h1
  have subordinate_pair : Tendsto (fun s => G (y s)) (𝓝 0) (𝓝 0) := by
    have h1 := h_g_exists.continuousAt.tendsto
    rwa [h_g_y0_eq_zero] at h1
  filter_upwards [subordinate_pair.eventually conductor_discriminant_bound_height_and_lattice_definitions, hyT.eventually hHG, h_y_pow_ne_zero] with s h1 h2 h3
  show h (G (y s)) = g (s ^ n)
  rw [h1, h2, h3]

end analytic_germ_fundamentals

theorem valuation_zero_divisor_factorization_result : valuation_zero_divisor_factorization := by
  intro h y kernel_nonzero homogeneous_form_eval_diophantine_approximation_main_2 h_intro_69
  obtain ⟨h', hh', hfh, height_bound_with_discriminant_height_and_lattice_definitions⟩ := analytic_germ_fundamentals.tov_nonempty h
  obtain ⟨y', hy', hfy, hy0⟩ := analytic_germ_fundamentals.tov_nonempty y
  obtain ⟨m, ψ, hψ, psi_zero_eq, hcomp⟩ := analytic_germ_fundamentals.analytic_division_by_another h' y' hh' hy' (height_bound_with_discriminant_height_and_lattice_definitions.trans homogeneous_form_eval_diophantine_approximation_main_2)
    (hy0.trans h_intro_69) (analytic_germ_fundamentals.nonzero_germ_not_locally_zero h kernel_nonzero h' hfh)
  refine ⟨m, analytic_germ_fundamentals.germ_of_analytic_at_zero ψ hψ, (analytic_germ_fundamentals.germ_of_analytic_eval_at_zero ψ hψ).trans psi_zero_eq, ?_⟩
  have fl_psi_eq_phi := analytic_germ_fundamentals.germ_of_analytic_eq_near_zero ψ hψ
  have hT : Tendsto (of_Over_pair (analytic_germ_fundamentals.germ_of_analytic_at_zero ψ hψ)) (𝓝 0) (𝓝 0) := by
    have h1 := Tendsto.congr' fl_psi_eq_phi.symm hψ.continuousAt.tendsto
    rwa [psi_zero_eq] at h1
  filter_upwards [hT.eventually hfh, fl_psi_eq_phi, hcomp, analytic_germ_fundamentals.germ_comp_pow_eq m y,
    (analytic_germ_fundamentals.tendsto_pow_zero_analytic_germ_fundamentals (m : ℕ) (PNat.ne_zero m)).eventually hfy] with s a b c d e
  rw [a, b, c, d, e]

end

end abc_analytic_foundation.P
