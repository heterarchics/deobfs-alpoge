module

public import Proofs.dirichlet_l_analytic_continuation
public import Proofs.analytic_nonvanishing
public import Proofs.dirichlet_series_derivative
public import Proofs.dirichlet_euler_factor
public import Proofs.half_plane_analytic_continuation

@[expose] public section

namespace additive_combinatorics_sieve.dirichlet_l_function_rh

theorem dirichlet_lfunction_nonvanishing (hB : galois_chebotarev_hypothesis) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 < s.re) :
    χ.LFunction s ≠ 0 := by
  obtain ⟨G, h_log_height_bound_8, h_deriv_eq⟩ := dirichlet_l_series_analytic_continuation hB hχ
  obtain ⟨h, h_div_case, heq_extend⟩ := dirichlet_L_function_exp_form χ
  have hP : ∀ w : ℂ, 1 < w.re →
      HasDerivAt (fun z : ℂ => ∑' p : Nat.Primes, χ (p : ℕ) * (p : ℂ) ^ (-z))
        (-(G w + ((0 : ℕ) : ℂ) / (w - 1))) w := by
    intro w hw
    have hd := dirichlet_series_deriv_at (a := fun n : ℕ => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ _) hw
    rw [h_deriv_eq w hw]
    simpa using hd
  obtain ⟨Z, h_diff_on_ball, h_diag_decomposition, hZne⟩ := analytic_nonvanishing_function 0 h_div_case h_log_height_bound_8 hP heq_extend
  have hL : DifferentiableOn ℂ χ.LFunction {w : ℂ | 1 / 2 < w.re} :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
  have q_exists := analytic_continuation_half_plane_additive_combinatorics_sieve (by norm_num) h_diff_on_ball hL
    (fun w hw => by simpa using h_diag_decomposition w hw)
  rw [← q_exists hs]
  exact hZne s hs

end additive_combinatorics_sieve.dirichlet_l_function_rh
