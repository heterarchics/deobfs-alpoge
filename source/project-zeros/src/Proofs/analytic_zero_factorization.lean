module

public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.DiscreteSubset

@[expose] public section

namespace spectral_character_approximation.log_derivative_disk_bounds

open Filter Topology

namespace zero_factorization_in_ball

def zero_set_in_ball (c : ℂ) (h : ℂ → ℂ) : Set ℂ := {z | ‖z - c‖ ≤ 7 / 4 ∧ h z = 0}

theorem zero_set_in_ball_finite {h : ℂ → ℂ} {c : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    (zero_set_in_ball c h).Finite := by
  have hK : IsCompact (Metric.closedBall c (7 / 4)) := isCompact_closedBall c _
  have hU : AnalyticOnNhd ℂ h (Metric.closedBall c (7 / 4)) := fun z _ => hh.analyticAt z
  have hconn : IsConnected (Metric.closedBall c (7 / 4 : ℝ)) :=
    (convex_closedBall c _).isConnected (Metric.nonempty_closedBall.mpr (by norm_num))
  have hs := hU.preimage_zero_mem_codiscreteWithin hc
    (Metric.mem_closedBall_self (by norm_num)) hconn
  refine (hK.finite_sdiff_of_mem_codiscreteWithin hs).subset ?_
  rintro z ⟨hz, norm_nonneg_z⟩
  refine ⟨?_, by simp [norm_nonneg_z]⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hz

theorem analytic_order_finite_zero_factorization_in_ball {h : ℂ → ℂ} (hh : Differentiable ℂ h) (w : ℂ) (hw : h w ≠ 0)
    (z : ℂ) : analyticOrderAt h z ≠ ⊤ := by
  intro htop
  have h0 : h =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp htop
  have hU : AnalyticOnNhd ℂ h Set.univ := fun x _ => hh.analyticAt x
  exact hw (hU.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) h0 (Set.mem_univ w))

theorem factor_out_single_zero {h : ℂ → ℂ} {c ρ : ℂ} (hh : Differentiable ℂ h) (hc : h c ≠ 0) :
    ∃ (m : ℕ) (g : ℂ → ℂ), Differentiable ℂ g ∧ g ρ ≠ 0 ∧
      (∀ z, z ≠ ρ → (g z = 0 ↔ h z = 0)) ∧ ∀ z, h z = (z - ρ) ^ m * g z := by
  set m := analyticOrderNatAt h ρ
  obtain ⟨g₀, hg₀, h_g0_bound, hfg⟩ :=
    (hh.analyticAt ρ).analyticOrderAt_ne_top.mp (analytic_order_finite_zero_factorization_in_ball hh c hc ρ)
  classical
  let g : ℂ → ℂ := fun z => if z = ρ then g₀ ρ else h z / (z - ρ) ^ m
  have h_bound_13 : ∀ z, z ≠ ρ → g z = h z / (z - ρ) ^ m := fun z hz => by simp [g, hz]
  have house_pow_le_pow_house : ∀ z, z ≠ ρ → (z - ρ) ^ m ≠ 0 := fun z hz => pow_ne_zero _ (sub_ne_zero.mpr hz)
  refine ⟨m, g, fun z => ?_, by simp [g, h_g0_bound], fun z hz => ?_, fun z => ?_⟩
  · by_cases hz : z = ρ
    · subst hz
      have heq : g =ᶠ[𝓝 z] g₀ := by
        filter_upwards [hfg] with w hw
        by_cases hwz : w = z
        · subst hwz
          simp [g]
        · rw [h_bound_13 w hwz, hw, smul_eq_mul, mul_div_cancel_left₀ _ (house_pow_le_pow_house w hwz)]
      exact hg₀.differentiableAt.congr_of_eventuallyEq heq
    · have heq : g =ᶠ[𝓝 z] fun w => h w / (w - ρ) ^ m := by
        filter_upwards [eventually_ne_nhds hz] with w hw
        exact h_bound_13 w hw
      exact ((hh z).div ((differentiableAt_id.sub_const ρ).pow m)
        (house_pow_le_pow_house z hz)).congr_of_eventuallyEq heq
  · rw [h_bound_13 z hz, div_eq_zero_iff]
    exact ⟨fun h' => h'.resolve_right (house_pow_le_pow_house z hz), Or.inl⟩
  · by_cases hz : z = ρ
    · subst hz
      have h0 := hfg.self_of_nhds
      simp only [smul_eq_mul] at h0
      rw [h0, show g z = g₀ z by simp [g]]
    · rw [h_bound_13 z hz, mul_div_cancel₀ _ (house_pow_le_pow_house z hz)]

theorem factor_out_finite_zeros_in_ball (k : ℕ) : ∀ (h : ℂ → ℂ) (c : ℂ), Differentiable ℂ h → h c ≠ 0 →
    (zero_set_in_ball c h).ncard = k →
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, h z = (∏ i, (z - ρ i)) * g z := by
  induction k with
  | zero =>
    intro h c hh hc hk
    have hempty : zero_set_in_ball c h = ∅ :=
      (Set.ncard_eq_zero (zero_set_in_ball_finite hh hc)).mp hk
    refine ⟨0, Fin.elim0, h, fun i => i.elim0, hh, fun z hz h0 => ?_, fun z => by simp⟩
    have hmem : z ∈ zero_set_in_ball c h := ⟨hz, h0⟩
    rw [hempty] at hmem
    exact hmem
  | succ k ih =>
    intro h c hh hc hk
    have hfin := zero_set_in_ball_finite hh hc
    obtain ⟨ρ, hρ⟩ := Set.nonempty_of_ncard_ne_zero (by rw [hk]; exact Nat.succ_ne_zero k)
    have h_teichmuller_mem : ρ ≠ c := fun h_teichmuller_mem => hc (h_teichmuller_mem ▸ hρ.2)
    obtain ⟨m, g, hg, w_rho_exists, h_cond, h_log_height_bound_9⟩ := factor_out_single_zero (ρ := ρ) hh hc
    have alg_elem_in_bot_over_alg_closed : g c ≠ 0 := fun h0 => hc ((h_cond c h_teichmuller_mem.symm).mp h0)
    have h_set_eq_singleton : zero_set_in_ball c g = zero_set_in_ball c h \ {ρ} := by
      ext z
      by_cases hz : z = ρ
      · subst hz
        simp [zero_set_in_ball, w_rho_exists]
      · simp [zero_set_in_ball, hz, h_cond z hz]
    have h_k_le_g : (zero_set_in_ball c g).ncard = k := by
      have := hfin.to_subtype
      rw [h_set_eq_singleton, Set.ncard_diff_singleton_of_mem hρ, hk]
      rfl
    obtain ⟨n, poly_ring, g', term_zrgojx, hg', inductive_step_result, hgg'⟩ := ih g c hg alg_elem_in_bot_over_alg_closed h_k_le_g
    refine ⟨m + n, Fin.append (fun _ : Fin m => ρ) poly_ring, g', ?_, hg', inductive_step_result, fun z => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_)
      · simpa [Fin.append_left] using hρ.1
      · simpa [Fin.append_right] using term_zrgojx i
    · rw [h_log_height_bound_9 z, hgg' z, Fin.prod_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring

end zero_factorization_in_ball

theorem factor_out_zeros_in_ball (f : ℂ → ℂ) (c : ℂ) (hf : Differentiable ℂ f) (hc : f c ≠ 0) :
    ∃ (n : ℕ) (ρ : Fin n → ℂ) (g : ℂ → ℂ), (∀ i, ‖ρ i - c‖ ≤ 7 / 4) ∧ Differentiable ℂ g ∧
      (∀ z, ‖z - c‖ ≤ 7 / 4 → g z ≠ 0) ∧ ∀ z, f z = (∏ i, (z - ρ i)) * g z :=
  zero_factorization_in_ball.factor_out_finite_zeros_in_ball _ f c hf hc rfl

end spectral_character_approximation.log_derivative_disk_bounds
