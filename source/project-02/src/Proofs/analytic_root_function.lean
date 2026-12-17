import Proofs.discriminant_fiber_algebra

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {k d : ℕ}

theorem analytic_eval_on_curve (u : integral_data k d) (z : ℂ × ℂ) : AnalyticAt ℂ (fun v : ℂ × ℂ => (u.F v.1).eval v.2) z := by
  simp only [integral_data.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  exact ((analyticAt_snd.pow _).sub (analyticAt_fst.pow _)).add (Finset.analyticAt_fun_sum _ fun p _ =>
    (analyticAt_const.mul (analyticAt_fst.pow _)).mul (analyticAt_snd.pow _))

theorem root_continuous_selection (u : integral_data k d) {z : ℂ × ℂ} (hz : z ∈ u.def_X univ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g z.1 ∧
    g z.1 = z.2 ∧ ∀ᶠ v in 𝓝 z, (u.F v.1).IsRoot v.2 ↔ v.2 = g v.1 := by
  have hf : ContDiffAt ℂ ⊤ (fun v : ℂ × ℂ => (u.F v.1).eval v.2) z := (analytic_eval_on_curve u z).contDiffAt
  have hc : (derivative (u.F z.1)).eval z.2 ≠ 0 := hz.2.1.eval₂_derivative_ne_zero (RingHom.id ℂ) hz.2.2
  have h₁ := ((hf.differentiableAt (by simp)).hasFDerivAt (x := (z.1, z.2))).comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)
  have hi : (fderiv ℂ (fun v : ℂ × ℂ => (u.F v.1).eval v.2) z ∘L .inr ℂ ℂ ℂ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hc), by
      rw [h₁.unique ((u.F z.1).hasDerivAt z.2).hasFDerivAt]
      ext
      simp⟩
  refine ⟨hf.implicitFunction (by simp) hi, (hf.contDiffAt_implicitFunction _ hi).analyticAt,
    hf.implicitFunction_apply_self _ hi, ?_⟩
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction (by simp) hi] with v frame_derivative_formula
  rw [eq_comm, ← frame_derivative_formula, hz.2.2.eq_zero]
  rfl

theorem discriminant_second_component_nonzero (u : integral_data k d) (Δ : MvPolynomial (Fin 1) ℂ) : (convex_hull_of_map u Δ).monodromy_around_circle Prod.snd := by
  intro O σ ⟨hO, hσ, h⟩ ξ hξ
  have hfst : ∀ ζ ∈ O, (σ ζ).1 = ζ 0 := fun ζ hζ => congrFun (h ζ hζ).2 0
  obtain ⟨g, hg, -, bounded_integral_power_and_root⟩ := root_continuous_selection u (h ξ hξ).1
  have heq : Prod.snd ∘ σ =ᶠ[𝓝 ξ] fun ζ => g (ζ 0) := by
    filter_upwards [(hσ.continuousAt (hO.mem_nhds hξ)).eventually bounded_integral_power_and_root, hO.mem_nhds hξ] with ζ h₁ h₂
    rw [← hfst ζ h₂]
    exact h₁.1 (h ζ h₂).1.2.2
  rw [hfst ξ hξ] at hg
  exact ((hg.differentiableAt.comp ξ (differentiableAt_apply (𝕜 := ℂ) 0 ξ)).congr_of_eventuallyEq
    heq).differentiableWithinAt

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
