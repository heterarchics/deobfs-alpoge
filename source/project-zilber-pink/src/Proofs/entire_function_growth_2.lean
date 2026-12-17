import Mathlib
import Proofs.hecke_character_lseries
import Proofs.galois_prime_count_linnik
import Proofs.dedekind_zeta_functional_eq
import Proofs.hecke_lseries_bounds

namespace invariant_function_structure
namespace artin_l_function_frobenius

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

theorem exists_differentiable_function_growth_bound (hhk : Hecke_functional_equation_and_growth) (add_order_eq_n_2 : Hecke_L_growth_bound) {K : Type} [Field K]
    [NumberField K] (c : HeckeCharacter K) (hc : ¬ c.is_trivial) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∃ C : ℝ, ∀ s : ℂ, ‖F s‖ ≤ C * Real.exp (C * ‖s‖ ^ (3 / 2 : ℝ))) ∧
      ∀ s : ℂ, 1 < s.re → F s = c.GammaFactors s * c.LSeries_2 s := by
  obtain ⟨⟨ξ, h_diff_at_2, h_deriv_at_slope, xi_ne_zero⟩, -⟩ := hhk K c
  obtain ⟨h1, h0⟩ := xi_ne_zero hc
  obtain ⟨C₀, hC₀⟩ := add_order_eq_n_2 K c ξ h_diff_at_2 h_deriv_at_slope
  set g : ℂ → ℂ := dslope ξ 0 with hg
  have hgd : Differentiable ℂ g := by
    rw [← differentiableOn_univ] at h_diff_at_2 ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 h_diff_at_2
  have hg1 : g 1 = 0 := by
    rw [hg, dslope_of_ne _ (one_ne_zero), slope_def_field, h1, h0]
    simp
  set F : ℂ → ℂ := dslope g 1 with hF
  have h_exists_f : Differentiable ℂ F := by
    rw [← differentiableOn_univ] at hgd ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hgd
  have hfac : ∀ s : ℂ, ξ s = s * ((s - 1) * F s) := by
    intro s
    have e1 := sub_smul_dslope_of_zero (f := ξ) (a := 0) h0 s
    have e2 := sub_smul_dslope_of_zero (f := g) (a := 1) hg1 s
    simp only [smul_eq_mul, sub_zero] at e1 e2
    rw [← e1, ← hg, ← e2]
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn
    h_exists_f.continuous.continuousOn
  refine ⟨F, h_exists_f, ⟨|C₀| + |B| + 1, fun s => ?_⟩, fun s hs => ?_⟩
  · have spectrum_map_comp_3 : (1 : ℝ) ≤ |C₀| + |B| + 1 := by linarith [abs_nonneg C₀, abs_nonneg B]
    have ht : (0 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have hE : (1 : ℝ) ≤ Real.exp ((|C₀| + |B| +    1) * ‖s‖ ^ (3 / 2 : ℝ)) :=
      Real.one_le_exp (mul_nonneg (by linarith)    ht)
    rcases le_or_gt ‖s‖ 2 with pfaffian_as_determinant_of_submatrix | pfaffian_as_determinant_of_submatrix
    · have := hB s (by rw [mem_closedBall_zero_iff]; exact pfaffian_as_determinant_of_submatrix)
      have hBC : B ≤ |C₀| + |B| + 1 := by linarith [le_abs_self B, abs_nonneg C₀]
      nlinarith
    · have hs1 : 1 ≤ ‖s - 1‖ := by
        have := norm_sub_norm_le s 1
        rw [norm_one] at this
        linarith
      have hnorm : ‖ξ s‖ = ‖s‖ * (‖s - 1‖ * ‖F     s‖) := by
        rw [hfac s, norm_mul, norm_mul]
      have f_eval_ortho : ‖F s‖ ≤ ‖ξ s‖ := by
        rw [hnorm]
        have hp : 1 ≤ ‖s‖ * ‖s - 1‖ := by nlinarith
        nlinarith [norm_nonneg (F s)]
      have h_c0_bound : C₀ ≤ |C₀| + |B| + 1 := by linarith [le_abs_self C₀, abs_nonneg B]
      calc ‖F s‖ ≤ ‖ξ s‖ := f_eval_ortho
        _ ≤ C₀ * Real.exp (C₀ * ‖s‖ ^ (3 / 2 :     ℝ)) := hC₀ s
        _ ≤ (|C₀| + |B| + 1) * Real.exp (C₀ * ‖s‖  ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h_c0_bound (Real.exp_pos _).le
        _ ≤ (|C₀| + |B| + 1) * Real.exp ((|C₀|     + |B| + 1) * ‖s‖ ^ (3 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_left _ (by    linarith)
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h_c0_bound ht)
  · have hs0 : s ≠ 0 := by
      intro h; rw [h] at hs; simp at hs; linarith
    have hs1 : s - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero] at h; rw [h] at hs; simp at hs
    have e := h_deriv_at_slope s hs
    rw [hfac s] at e
    have : s * (s - 1) * F s = s * (s - 1) * (c.GammaFactors s * c.LSeries_2 s) := by
      rw [mul_assoc s, e]; ring
    exact mul_left_cancel₀ (mul_ne_zero hs0 hs1) this

end

end artin_l_function_frobenius
end invariant_function_structure
