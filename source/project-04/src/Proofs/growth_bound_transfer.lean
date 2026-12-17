module
public import Proofs.iterated_growth_bound
public import Proofs.conditional_height_consequences
public import Proofs.main_existence

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main

open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_counting_lift.polynomial_height_finiteness

theorem bivariate_bound_implies_linear_growth (G : ℕ → ℕ) (h : bivariate_bound_specialization_1 G) :
    pointwise_linear_growth_bound := by
  intro P m k N f nonvanishing_log_representation ε hε
  obtain ⟨g₁, T, hb₁, h_obtain_fourth⟩ := main_theorem_4 P m k N f nonvanishing_log_representation
  obtain ⟨g, q, p, hg, hb, -, hpb, hq, hp⟩ :=
    polynomial_common_denominator_existence P T m k f ⌈1 / ε⌉₊ g₁ hb₁ h_obtain_fourth
  obtain ⟨U, hU⟩ := height_bound_via_algebraic_independence_polynomial_height_finiteness P m k f T hb.1.2.1 q p hq hp (G g)
  refine ⟨U, fun d => ⟨(G (g + d) : ℝ), hU d ε (fun L => (G (g + d) : ℝ) * (1 + L)) ?_⟩⟩
  intro F _ _ y hd hy hex
  subst hd
  rcases h g P T m k N f p (aeval P.x q) hb nonvanishing_log_representation hpb hp F y hy with hE | homogeneous_poly_eval_bound_galois_valuation_analytic_structure
  · exact absurd hE hex
  · have h_coeff_eq_6 : 1 / ε ≤ (g : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hg)
    have hε' : (1 : ℝ) / (g + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hε] at h_coeff_eq_6
      nlinarith
    have hy0 : 0 ≤ logHeight y / finrank ℚ F :=
      div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have key : ((k : ℝ) + 1 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        (k + ε) * (logHeight y / finrank ℚ F) :=
      mul_le_mul_of_nonneg_right (by linarith) hy0
    linarith

theorem growth_condition_implies_affine_slope_bound (G : ℕ → ℕ) (h : bivariate_bound_specialization_2 G) :
    affine_slope_growth_bound_diophantine_approximation_height_bounds := by
  intro P m k N f nonvanishing_log_representation d ε hε
  obtain ⟨g₁, T, hb, hfr⟩ := main_theorem_4 P m k N f nonvanishing_log_representation
  obtain ⟨g, q, p, hg, hbg, -, hp, hq, hqp⟩ :=
    polynomial_common_denominator_existence P T m k f ⌈1 / ε⌉₊ g₁ hb hfr
  obtain ⟨U, hU⟩ := height_bound_via_algebraic_independence_polynomial_height_finiteness P m k f T hbg.1.2.1 q p hq hqp (G (g + d))
  have h_coeff_eq_6 : 1 / ((g : ℝ) + 1) ≤ ε := by
    have h1 : 1 / ε ≤ g := (Nat.le_ceil (1 / ε)).trans (by exact_mod_cast hg)
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨U, (G (g + d) : ℝ), hU d ε _ fun F _ _ y h_exists_f hy hex => ?_⟩
  rcases h g P T m k N f p (aeval P.x q) hbg nonvanishing_log_representation hp hqp F y hy with hex' | hle
  · rw [h_exists_f] at hex'
    exact absurd hex' hex
  · rw [h_exists_f] at hle
    have h0 : 0 ≤ logHeight y / (d : ℝ) := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    have hmul : ((k : ℝ) + 1 / ((g : ℝ) + 1)) * (logHeight y / d) ≤ (k + ε) * (logHeight y / d) :=
      mul_le_mul_of_nonneg_right (by linarith) h0
    linarith

theorem growth_condition_implies_height_bound_derivation_valuation_main (G : ℕ → ℕ) (h : multiplicative_bound_property_derivation_valuation_main G) :
    height_bound_conjecture_diophantine_approximation_height_bounds := by
  intro P m f _ nonvanishing_log_representation hind
  obtain ⟨g, T, hb, -⟩ := main_theorem_4 P m 0 (P.n + 1) f nonvanishing_log_representation
  obtain ⟨U, _, hU⟩ := pair_nonvanishing_and_avoidance P f T hb.1.2.1 (G g) (q := 1) one_ne_zero
  refine ⟨U, (G g : ℝ), fun d => ⟨(G (g + d) : ℝ), ?_⟩⟩
  intro F _ _ hd φ
  subst hd
  rcases h g P T m f hb nonvanishing_log_representation hind F _ (pair_extension_preserves_property P U φ) with hex | hle
  · exact absurd hex (hU F φ).2
  · exact hle

end bounded_height_framework.derivation_valuation_main
