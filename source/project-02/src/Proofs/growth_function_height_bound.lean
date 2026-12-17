module
public import Proofs.algebraic_independence_height_3
public import Proofs.poly_common_denominator

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem height_bound_with_growth_function_polynomial_height_finiteness (hF : existence_of_type_and_map) (G : ℕ → ℕ) (h : height_bound_mL_over_d_variant G) :
    affine_slope_growth_bound_diophantine_approximation_height_bounds := by
  intro P m k N f nonvanishing_log_representation d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := hF P m k N f nonvanishing_log_representation
  obtain ⟨g, q, p, hg, hbg, term_djramt, hp, hq, hqp⟩ :=
    polynomial_common_denominator_existence P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := height_bound_via_algebraic_independence_polynomial_height_finiteness P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have h_coeff_eq_6 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y h_exists_f_3 hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg term_djramt hp hqp F y hy with hex' | hle
  · rw [h_exists_f_3] at hex'
    exact absurd hex' hex
  · rw [h_exists_f_3] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

end bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness
