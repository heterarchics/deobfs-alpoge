import Proofs.braid_monodromy_axioms

noncomputable section

open Set Filter Topology Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.differentiability_of_polynomial_roots

private lemma polynomial_eval_expansion_differentiability_of_polynomial_roots {d : ℕ} (b : Fin d → ℂ) (z : ℂ) :
    (pad_with_N b).eval z = z ^ d + ∑ j, b j * z ^ (j : ℕ) := by
  simp [pad_with_N, eval_finsetSum]

private lemma has_deriv_at_div_zero_num {q r : ℂ → ℂ} {w₀ q' : ℂ} (hq : HasDerivAt q q' w₀)
    (zero_character_bounded_denominator : q w₀ = 0) (hr : ContinuousAt r w₀) (hr0 : r w₀ ≠ 0) :
    HasDerivAt (fun w => q w / r w) (q' / r w₀) w₀ := by
  rw [hasDerivAt_iff_tendsto_slope] at hq ⊢
  have eventually_near_zero_3 : slope (fun w => q w / r w) w₀ = fun w => slope q w₀ w / r w := by
    funext w
    simp only [slope_def_field, zero_character_bounded_denominator, zero_div, sub_zero]
    ring
  rw [eventually_near_zero_3]
  exact hq.div (hr.tendsto.mono_left nhdsWithin_le_nhds) hr0

theorem differentiable_roots_of_polynomial {d : ℕ} {c F : ℂ → Fin d → ℂ} {w₀ : ℂ}
    (hc : DifferentiableAt ℂ c w₀) (hF : ContinuousAt F w₀)
    (hFc : ∀ᶠ w in 𝓝 w₀, pad_with_N (c w) = ∏ i, (X - C (F w i)))
    (hinj : Function.Injective (F w₀)) : DifferentiableAt ℂ F w₀ := by
  rw [differentiableAt_pi]
  intro i
  set z₀ := F w₀ i with hz₀
  have hcj : ∀ j, DifferentiableAt ℂ (fun w => c w j) w₀ := differentiableAt_pi.1 hc
  have h_scaled_product_cont : ∀ j, ContinuousAt (fun w => F w j) w₀ := fun j =>
    (continuous_apply j).continuousAt.comp hF
  set q : ℂ → ℂ := fun w => (pad_with_N (c w)).eval z₀ with hq_def
  set r : ℂ → ℂ := fun w => ∏ j ∈ Finset.univ.erase i, (z₀ - F w j) with h_def_4
  have hq : DifferentiableAt ℂ q w₀ := by
    simp only [hq_def, polynomial_eval_expansion_differentiability_of_polynomial_roots]
    exact (differentiableAt_const _).add
      (DifferentiableAt.fun_sum fun j _ => (hcj j).mul_const _)
  have hfac : ∀ᶠ w in 𝓝 w₀, q w = (z₀ - F w i) * r w := by
    filter_upwards [hFc] with w hw
    simp only [hq_def, h_def_4, hw, eval_prod, eval_sub, eval_X, eval_C]
    exact (Finset.mul_prod_erase _ (fun j => z₀ - F w j) (Finset.mem_univ i)).symm
  have hr : ContinuousAt r w₀ := by
    simp only [h_def_4]
    exact tendsto_finsetProd _ fun j _ => (continuousAt_const.sub (h_scaled_product_cont j) : ContinuousAt _ w₀)
  have hr0 : r w₀ ≠ 0 := by
    simp only [h_def_4]
    refine Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => ?_
    exact (Finset.ne_of_mem_erase hj) (hinj h).symm
  have zero_character_bounded_denominator : q w₀ = 0 := by
    have := hfac.self_of_nhds
    rw [this, hz₀, sub_self, zero_mul]
  have h_r_ne_zero_2 : ∀ᶠ w in 𝓝 w₀, r w ≠ 0 := hr.eventually_ne hr0
  have heq : (fun w => F w i) =ᶠ[𝓝 w₀] fun w => z₀ - q w / r w := by
    filter_upwards [hfac, h_r_ne_zero_2] with w hw hw'
    rw [hw, mul_div_cancel_right₀ _ hw']
    ring
  rw [heq.differentiableAt_iff]
  exact (differentiableAt_const _).sub
    (has_deriv_at_div_zero_num hq.hasDerivAt zero_character_bounded_denominator hr hr0).differentiableAt

end bounded_height_framework.height_bound_conjectures_2.root_continuation_monodromy.differentiability_of_polynomial_roots
