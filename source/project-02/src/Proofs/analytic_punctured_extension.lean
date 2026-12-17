import Proofs.branch_chart_structure
import Proofs.fiber_bijection_interpolation

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : integral_data k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}

private theorem complex_norm_ball_is_nhds_zero {n : ℕ} (hn : 0 < n) (hr : 0 < r) : {s : ℂ | ‖s‖ ^ n < r} ∈ 𝓝 (0 : ℂ) :=
  (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa [hn.ne'] using hr)

theorem branch_chart_data.analytic_extension_of_punctured_function (hE : branch_chart_data u Δ β e σ r) (H : extended_cell_structure φ f b u Δ x) (i : ι) (y : B) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G =ᶠ[𝓝[≠] 0] fun s => x (σ i s) y := by
  obtain ⟨⟨V_smoothness_transfer, -⟩, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := (H.regular fun z => x z y).1 ⟨y, fun _ _ => rfl⟩
  obtain ⟨ρ, hρ, M, hM⟩ := homogeneous_poly_eval_bound_galois_valuation_analytic_structure β
  have hs := complex_norm_ball_is_nhds_zero (hE.index_pos i) (lt_min hE.pos hρ)
  have hsub : {s : ℂ | ‖s‖ ^ e i < min r ρ} \ {0} ⊆ punctured_disk (e i) r := fun s h => ⟨h.2, (lt_min_iff.1 h.1).1⟩
  refine ⟨_, (Complex.differentiableOn_update_limUnder_of_bddAbove hs ((hE.V_smoothness_transfer _ V_smoothness_transfer i).mono hsub)
    ⟨M, ?_⟩).analyticAt hs, ?_⟩
  · rintro _ ⟨s, h, rfl⟩
    obtain ⟨h₁, h₂⟩ := hE.mem i s (hsub h)
    refine hM _ ⟨?_, h₁.2⟩
    rw [h₂, mem_ball_iff_norm, add_sub_cancel_left, norm_pow]
    exact (lt_min_iff.1 h.1).2
  · filter_upwards [self_mem_nhdsWithin] with s h
    exact Function.update_of_ne h _ _

theorem branch_chart_data.pi_adic_approximation (hE : branch_chart_data u Δ β e σ r) (H : extended_cell_structure φ f b u Δ x) (i : ι) :
    ∃ p ∈ adjoin_element_of_sequence φ β, ∀ y, Tendsto (fun s => x (σ i s) y) (𝓝[≠] 0) (𝓝 (p y)) := by
  have h : ∀ y, ∃ c, Tendsto (fun s => x (σ i s) y) (𝓝[≠] 0) (𝓝 c) := fun y =>
    let ⟨G, hG, hG'⟩ := hE.analytic_extension_of_punctured_function H i y
    ⟨G 0, hG.continuousAt.continuousWithinAt.tendsto.congr' hG'⟩
  choose p hp using h
  have hc : ∀ c, p (algebraMap ℂ B c) = algebraMap ℂ ℂ c := fun c =>
    tendsto_nhds_unique (hp _) (by simpa only [AlgHom.commutes] using tendsto_const_nhds)
  refine ⟨{ toFun := p
            map_one' := by simpa only [map_one] using hc 1
            map_mul' := fun y z => tendsto_nhds_unique (hp _) (by simpa only [map_mul] using (hp y).mul (hp z))
            map_zero' := by simpa only [map_zero] using hc 0
            map_add' := fun y z => tendsto_nhds_unique (hp _) (by simpa only [map_add] using (hp y).add (hp z))
            commutes' := hc }, tendsto_nhds_unique (hp φ) ?_, hp⟩
  have h₀ : Tendsto (fun s : ℂ => β + s ^ e i) (𝓝[≠] 0) (𝓝 β) := tendsto_nhdsWithin_of_tendsto_nhds
    (Continuous.tendsto' (by fun_prop) _ _ (by simp [(hE.index_pos i).ne']))
  refine h₀.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (complex_norm_ball_is_nhds_zero (hE.index_pos i) hE.pos)]
    with s h₁ h₂
  obtain ⟨h₃, h₄⟩ := hE.mem i s ⟨h₁, h₂⟩
  rw [(H.point _ h₃).1, h₄]

theorem vanishing_derivatives_imply_bounded_order {F G : ℂ → ℂ} (hG : AnalyticAt ℂ G 0) (hF : G =ᶠ[𝓝[≠] 0] F) {n : ℕ}
    (h : ∀ m < n, iteratedDeriv m G 0 = 0) : bounded_depth_valuation_condition.bounded_order_at_origin F n := by
  obtain ⟨g, hg, h_g_dominates⟩ := (natCast_le_analyticOrderAt hG).1
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hG).2 h)
  refine ⟨‖g 0‖ + 1, ?_⟩
  filter_upwards [hF, nhdsWithin_le_nhds h_g_dominates,
    nhdsWithin_le_nhds (hg.continuousAt.norm.eventually_lt_const (lt_add_one ‖g 0‖))] with s h₁ h₂ h₃
  rw [← h₁, h₂, sub_zero, norm_smul, norm_pow, zpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right h₃.le (by positivity)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
