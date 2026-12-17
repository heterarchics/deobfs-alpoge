import Mathlib
import Proofs.hecke_character_lseries
import Proofs.poisson_summation_zeta

namespace invariant_function_structure

namespace mellin_transform_zeta

open NumberField NumberField.InfinitePlace Complex

theorem analytic_continuation_agreement {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ s : ℂ, 1 < s.re → f s = g s) : f = g := by
  have bilinear_form_add_left_pointwise_product_bilinear_shift : AnalyticOnNhd ℂ f Set.univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have hga : AnalyticOnNhd ℂ g Set.univ := hg.differentiableOn.analyticOnNhd isOpen_univ
  refine AnalyticOnNhd.eq_of_eventuallyEq bilinear_form_add_left_pointwise_product_bilinear_shift hga (z₀ := (2 : ℂ)) ?_
  have hU : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2 : (2 : ℂ) ∈ {s : ℂ | 1 < s.re} := by
    show (1 : ℝ) < (2 : ℂ).re
    norm_num
  filter_upwards [hU.mem_nhds h2] with s hs using h s hs

theorem divisibility_by_s_of_differentiable {G : ℂ → ℂ} (hG : Differentiable ℂ G) (h0 : G 0 = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, s * f s = G s := by
  refine ⟨dslope G 0, ?_, fun s => ?_⟩
  · rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]
    exact hG.differentiableOn
  · have := sub_smul_dslope G 0 s
    simpa [h0] using this

theorem norm_beta_pow_s_bound {β : ℝ} (hβ : 0 < β) (s : ℂ) :
    ‖(β : ℂ) ^ s‖ ≤ Real.exp (|Real.log β| * ‖s‖) := by
  rw [norm_cpow_eq_rpow_re_of_pos hβ, Real.rpow_def_of_pos hβ]
  apply Real.exp_le_exp.mpr
  calc Real.log β * s.re ≤ |Real.log β * s.re| := le_abs_self _
    _ = |Real.log β| * |s.re| := abs_mul _ _
    _ ≤ |Real.log β| * ‖s‖ := mul_le_mul_of_nonneg_left (abs_re_le_norm s) (abs_nonneg _)

theorem exp_growth_dominates (C : ℝ) : ∃ C' : ℝ, ∀ s : ℂ,
    C * Real.exp (C * ‖s‖) ≤ C' * Real.exp (C' * ‖s‖ ^ (3 / 2 : ℝ)) := by
  refine ⟨|C| * Real.exp |C| + |C|, fun s => ?_⟩
  have hx : 0 ≤ ‖s‖ := norm_nonneg s
  have hp : 0 ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hx _
  have key : ‖s‖ ≤ 1 + ‖s‖ ^ (3 / 2 : ℝ) := by
    rcases le_or_gt ‖s‖ 1 with h | h
    · linarith
    · have := Real.self_le_rpow_of_one_le h.le (by norm_num : (1 : ℝ) ≤ 3 / 2)
      linarith
  have hA : 0 ≤ |C| := abs_nonneg C
  have hE : 0 ≤ |C| * Real.exp |C| := by positivity
  calc C * Real.exp (C * ‖s‖) ≤ |C| * Real.exp (|C| * ‖s‖) := by
        have h1 : C * ‖s‖ ≤ |C| * ‖s‖ := mul_le_mul_of_nonneg_right (le_abs_self C) hx
        have h2 : Real.exp (C * ‖s‖) ≤ Real.exp (|C| * ‖s‖) := Real.exp_le_exp.mpr h1
        calc C * Real.exp (C * ‖s‖) ≤ |C| * Real.exp (C * ‖s‖) :=
              mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
          _ ≤ |C| * Real.exp (|C| * ‖s‖) := mul_le_mul_of_nonneg_left h2 hA
    _ ≤ |C| * (Real.exp |C| * Real.exp (|C| * ‖s‖ ^ (3 / 2 : ℝ))) := by
        rw [← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hA
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left key hA
        rw [mul_add, mul_one] at this
        linarith
    _ = (|C| * Real.exp |C|) * Real.exp (|C| * ‖s‖ ^ (3 / 2 : ℝ)) := by ring
    _ ≤ (|C| * Real.exp |C| + |C|) *
          Real.exp ((|C| * Real.exp |C| + |C|) * ‖s‖ ^ (3 / 2 : ℝ)) := by
        apply mul_le_mul (by linarith) _ (Real.exp_pos _).le (by positivity)
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hp
        linarith

end mellin_transform_zeta

end invariant_function_structure
