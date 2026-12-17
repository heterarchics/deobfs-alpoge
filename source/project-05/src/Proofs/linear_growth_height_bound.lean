module
public import Proofs.algebraic_independence_height_2
public import Proofs.poly_common_denominator

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding

theorem pointwise_linear_growth_bound_from_height_variant (hF : existence_of_type_and_map) (G : ℕ → ℕ) (h : height_bound_G_variant G) :
    pointwise_linear_growth_bound := by
  intro P m k N f nonvanishing_log_representation ε hε
  obtain ⟨g₁, T, hb₁, h_obtain_fourth⟩ := hF P m k N f nonvanishing_log_representation
  obtain ⟨g, q, p, hg, hb, hfr, hpb, hq, hp⟩ :=
    polynomial_common_denominator_existence P T m k f ⌈1 / ε⌉₊ g₁ hb₁ h_obtain_fourth
  obtain ⟨U, hU⟩ := height_bound_via_algebraic_independence_polynomial_height_finiteness P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb hfr hpb hp F y hy with hE | homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  · exact absurd hE hex
  · have h_coeff_eq_7 : 1 / ε ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg)
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h_coeff_eq_7
      nlinarith
    have hy0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have key : ((k : ℝ) + 1 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        (k + ε) * (logHeight y / finrank ℚ F) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith

end bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness
