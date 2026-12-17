module

public import Proofs.generalized_rh_nonvanishing
public import Proofs.half_plane_antiderivative
public import Proofs.half_plane_analytic_continuation
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

namespace additive_combinatorics_sieve

open Complex Filter Topology Set NumberField

theorem zeta_function_log_deriv_condition (K : Type*) [Field K] [NumberField K] {P h G : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re})
    (hG : DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re})
    (hP : ∀ w : ℂ, 1 < w.re → HasDerivAt P (-(G w + 1 / (w - 1))) w)
    (hζ : ∀ w : ℂ, 1 < w.re → dedekindZeta K w = exp (P w + h w)) :
    generalized_rh_half_plane_nonvanishing K (1 / 2) := by
  have half_r_s_eq := half_plane_is_open_additive_combinatorics_sieve (1 / 2)
  have hφ : DifferentiableOn ℂ (fun w => deriv h w - G w) {w : ℂ | 1 / 2 < w.re} :=
    (hh.deriv half_r_s_eq).sub hG
  obtain ⟨U, hU⟩ := antiderivative_on_half_plane hφ
  set Ψ : ℂ → ℂ := fun w => log (w - 1) + P w + h w with hΨ
  have h_total_degree_bound_2 : ∀ w : ℂ, 1 < w.re → HasDerivAt Ψ (deriv h w - G w) w := by
    intro w hw
    have hw1 : w - 1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    have nonvanishing_log_representation : HasDerivAt (fun t => log (t - 1)) (1 / (w - 1)) w :=
      ((hasDerivAt_id w).sub_const 1).clog hw1
    have sl2_lower_nonzero : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (half_r_s_eq.mem_nhds (by simp only [mem_ofPred_eq]; linarith))).hasDerivAt
    convert (nonvanishing_log_representation.add (hP w hw)).add sl2_lower_nonzero using 1
    ring
  have house_one_le_one_house_function_and_theta_polynomials := half_plane_is_open_additive_combinatorics_sieve 1
  have hsub : {w : ℂ | 1 < w.re} ⊆ {w : ℂ | 1 / 2 < w.re} := fun w hw => by
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  have hD : DifferentiableOn ℂ (fun w => U w - Ψ w) {w : ℂ | 1 < w.re} := fun w hw =>
    ((hU w (hsub hw)).differentiableAt.sub (h_total_degree_bound_2 w hw).differentiableAt).differentiableWithinAt
  have hD' : EqOn (deriv fun w => U w - Ψ w) 0 {w : ℂ | 1 < w.re} := fun w hw => by
    have hd := ((hU w (hsub hw)).sub (h_total_degree_bound_2 w hw)).deriv
    rw [sub_self] at hd
    rw [Pi.zero_apply]
    exact hd
  obtain ⟨a, ha⟩ := house_one_le_one_house_function_and_theta_polynomials.exists_is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    hD hD'
  refine ⟨fun w => exp (U w - a), fun w hw => ?_, fun w hw => ?_, fun w _ => exp_ne_zero _⟩
  · exact ((hU w hw).differentiableAt.sub_const a).cexp.differentiableWithinAt
  · have h1 : U w - a = Ψ w := by linear_combination ha w hw
    have hw0 : w - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [sub_re, one_re, zero_re] at this
      linarith
    simp only [h1, hΨ, hζ w hw, add_assoc, exp_add, exp_log hw0]

end additive_combinatorics_sieve
