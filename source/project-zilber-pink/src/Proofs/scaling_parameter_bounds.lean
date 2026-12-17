module
public import Proofs.sieve_parameter_context

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

namespace sieve_parameter_context
variable (sc : sieve_parameter_context)

theorem omega_set_nonempty : sc.ω.S.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h1 := sc.ω.gaussian_sum_one_dim_bound
  rw [h, Finset.sum_empty] at h1
  exact zero_ne_one h1

theorem Y_lower_bound_seven : (7 : ℝ) ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.omega_set_nonempty
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
  exact h7.trans (sc.scaled_component_has P hP).2

theorem lo_bounded_by_Y : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ := sc.omega_set_nonempty
  exact (sc.scaled_component_has P hP).1.trans (sc.scaled_component_has P hP).2

theorem log_Y_at_least_one : 1 ≤ Real.log sc.Y := by
  rw [Real.le_log_iff_exp_le (by linarith [sc.Y_lower_bound_seven])]
  have := Real.exp_one_lt_d9
  linarith [sc.Y_lower_bound_seven]

theorem log_Y_leq_T : Real.log sc.Y ≤ sc.T := by
  have hn : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
  have hl := sc.log_Y_at_least_one
  nlinarith [sc.log_bound_13]

theorem n_leq_T : (sc.n : ℝ) ≤ sc.T := by
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  have hl := sc.log_Y_at_least_one
  nlinarith [sc.log_bound_13]

theorem lambda_le_Y_squared : sc.ω.Λ ≤ sc.Y ^ 2 := by
  have h_pow_lt_one := sc.Y_lower_bound_seven
  have hΛ := sc.ω.h_lambda_positive
  have h1 : (1 : ℝ) ≤ (∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ)) / sc.ω.Λ := by
    rw [← sc.ω.gaussian_sum_one_dim_bound, Finset.sum_div]
    exact Finset.sum_le_sum fun P hP => sc.ω.schwarz_lemma_with_log_term P hP
  have h2 : sc.ω.Λ ≤ ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) := by
    rw [le_div_iff₀ hΛ, one_mul] at h1
    exact h1
  have h3 : ∑ P ∈ sc.ω.S, Real.log ((P : ℕ) : ℝ) ≤ sc.ω.S.card * Real.log sc.Y := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun P hP => Real.log_le_log ?_ (sc.scaled_component_has P hP).2
    exact_mod_cast (P.2.pos)
  have h4 : (sc.ω.S.card : ℝ) ≤ sc.Y + 1 := by
    have hc : sc.ω.S.card ≤ (Finset.range (⌊sc.Y⌋₊ + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) ?_ ?_
      · intro P hP
        have hle : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
        simp only [Finset.coe_range, Set.mem_Iio]
        exact Nat.lt_succ_of_le (Nat.le_floor hle)
      · intro P _ Q _ h
        exact Subtype.val_injective h
    rw [Finset.card_range] at hc
    have : ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ) ≤ sc.Y + 1 := by
      push_cast
      linarith [Nat.floor_le (show (0 : ℝ) ≤ sc.Y by linarith)]
    exact (by exact_mod_cast hc : (sc.ω.S.card : ℝ) ≤ ((⌊sc.Y⌋₊ + 1 : ℕ) : ℝ)).trans this
  have h5 : Real.log sc.Y ≤ sc.Y - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have reduction_coordinate_height_dichotomy : 0 ≤ Real.log sc.Y := by linarith [sc.log_Y_at_least_one]
  have h7 : (sc.ω.S.card : ℝ) * Real.log sc.Y ≤ (sc.Y + 1) * (sc.Y - 1) :=
    mul_le_mul h4 h5 reduction_coordinate_height_dichotomy (by linarith)
  nlinarith

theorem log_ratio_le_two_T : 20 * Real.log (sc.G / sc.e) ≤ 2 * sc.T := by
  have hG : 0 < sc.G := by linarith [sc.sc_T_lower_bound, sc.t_upper_bound]
  have const_fn_bound : 0 < sc.G / sc.e := div_pos hG sc.chain_edge_lengths_positive
  have hY : 0 < sc.Y := by linarith [sc.Y_lower_bound_seven]
  have h1 : (sc.G / sc.e) ^ 20 ≤ sc.Y ^ 2 := sc.scale_bound.trans sc.lambda_le_Y_squared
  have h2 := Real.log_le_log (pow_pos const_fn_bound 20) h1
  rw [Real.log_pow, Real.log_pow] at h2
  push_cast at h2
  linarith [sc.log_Y_leq_T]

theorem log_ratio_le_T : Real.log (sc.G / sc.e) ≤ sc.T := by
  have := sc.log_ratio_le_two_T
  have hT : 0 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  linarith

end sieve_parameter_context

theorem log_beta_le_T {c : ℕ} (hc : 1 ≤ c) {sc : sieve_parameter_context} {g : Parameters} (h : parameter_constraints_main_result_estimates c sc g) :
    Real.log g.β ≤ sc.T := by
  obtain ⟨-, hW⟩ := h
  obtain ⟨-, -, h_bound_114, hlo, -⟩ := hW
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith
  have h_continuous_4 : sc.T ≤ sc.T ^ c := le_self_pow₀ analytic_approx_3 (by omega)
  have hβ : (1 : ℝ) ≤ g.β := by linarith
  have beta_in_t : g.β ≤ g.β * sc.T := le_mul_of_one_le_right (by linarith) analytic_approx_3
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_beta_bound_3 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ h_product_ge_one (by omega)
  have hle : g.β ≤ sc.Y := beta_in_t.trans (h_beta_bound_3.trans (hlo.trans sc.lo_bounded_by_Y))
  exact (Real.log_le_log (by linarith) hle).trans sc.log_Y_leq_T

end additive_combinatorics_sieve
