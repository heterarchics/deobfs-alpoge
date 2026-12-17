module
public import Proofs.sieve_parameter_constraints

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve

set_option maxHeartbeats 800000 in
theorem main_compression_existence_additive_combinatorics_sieve (κ : ℕ) (hκ : 10 ≤ κ) :
    ∃ c c' : ℕ, 3 * κ ≤ c ∧ ∀ (m : ℕ) (ℓ : ℝ) (sc : sieve_parameter_context) (g : Parameters) (L : ℕ),
      c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc.Y ≤ 4 * sc.lo → parameter_constraints_main_result_estimates c' sc g →
      Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
      (m : ℝ) ^ c' ≤ Real.exp (L * g.η) →
      4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η) →
      (m : ℝ) ^ c' ≤ sc.T →
      ∃ (h k : ℕ) (S G : ℝ),
        parameter_constraints_structure_additive_combinatorics_sieve κ sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) ∧
        S ^ 3 ≤ (m : ℝ) ^ c' ∧ sc.τ ≤ delta_i S ∧ sc.e ≤ ((m : ℝ) ^ 30)⁻¹ ∧
        (∀ rho_image_in_ball : ℕ, sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ rho_image_in_ball → Real.log rho_image_in_ball ≤ m * ℓ ^ 2 →
          sieving_condition_additive_combinatorics_sieve κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) (2 * m) rho_image_in_ball) ∧
        (∀ q : ℕ, sc.Y * (g.β * sc.T) ^ c' ≤ q → Real.log q ≤ m * ℓ ^ 2 →
          sieving_condition_additive_combinatorics_sieve κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) 1 q) := by
  refine ⟨40 * κ + 2, 10 ^ 7 * κ ^ 3, by omega, ?_⟩
  intro m ℓ sc g L preservation height_bound_9 hn of_target_result hR h_log_y_eq h_p_adic_exp h_continuous hη hypothesis_ref htop hT
  obtain ⟨⟨he, term_kzinvj⟩, hK, k_eta_bound, h_bound_114, hlo, hΛ, hfl, volume_real_thin_eq, h_bound_plus_kappa⟩ := hR
  set c' := 10 ^ 7 * κ ^ 3 with hc'
  set a := 40 * κ * κ + 40 * κ + 4 with ha
  have transfer_prop_a : 100 ≤ κ * κ := by nlinarith
  have k_at_least_three : 1000 ≤ κ * κ * κ := by nlinarith
  have c_prime_eq : c' = 10 ^ 7 * (κ * κ * κ) := by rw [hc']; ring
  have integral_valued_implies_bounded_denominator : (40 * κ + 1) * κ ≤ c' := by rw [c_prime_eq]; nlinarith
  have norm_inv_two_rat_le_one : a + (a + 40 * κ) * κ ≤ c' := by rw [c_prime_eq, ha]; nlinarith
  have hq3 : 2000 * κ * 1000 ≤ c' := by rw [c_prime_eq]; nlinarith
  have hq4 : 40 * κ * 20 ≤ c' := by rw [c_prime_eq]; nlinarith
  have six_fifths_q_le_pow5 : a + 3 ≤ c' := by nlinarith
  have h_six_q_pow_pos : 40 * κ * 3 ≤ c' := by nlinarith
  have coeff_le_scaled : 40 * κ + 2 + 3 ≤ c' := by nlinarith
  have h_pow_ineq_5 : 10 ^ 6 ≤ c' := by rw [c_prime_eq]; nlinarith
  have q_le_q_pow_ten : 40 * κ * κ ≤ c' := by rw [c_prime_eq]; nlinarith
  have h_kappa_bound : 40 * κ + 4 ≤ a := by rw [ha]; nlinarith
  have kappa_times_a_bound : 40 * κ * κ ≤ a := by rw [ha]; nlinarith
  have hmN : 10 ^ 6 ≤ m := le_trans h_pow_ineq_5 preservation
  have hm : (10 : ℝ) ^ 6 ≤ m := by exact_mod_cast hmN
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have monic_map_eq : (m : ℝ) ≤ (m : ℝ) ^ c' := le_self_pow₀ hm1 (by omega)
  have h_applied_12 : (m : ℝ) ≤ sc.T := monic_map_eq.trans hT
  have power_monotone_bound : ∀ p q : ℕ, p ≤ q → (m : ℝ) ^ p ≤ sc.T ^ q := fun p q hpq =>
    (pow_le_pow_left₀ hm0.le h_applied_12 p).trans (pow_le_pow_right₀ analytic_approx_3 hpq)
  have h_cd_positive : ∀ p : ℕ, p ≤ c' → sc.T ^ p ≤ g.β := fun p hp => (pow_le_pow_right₀ analytic_approx_3 hp).trans h_bound_114
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_bound_114
  have beta_ne_zero : (0 : ℝ) < g.β := g.beta_pos_x
  set B := g.β * sc.T with hB
  have hB1 : (1 : ℝ) ≤ B := one_le_mul_of_one_le_of_one_le one_le_exp_beta analytic_approx_3
  have hB0 : (0 : ℝ) < B := by linarith
  have h_equivariant_perm : sc.T ≤ B := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have h_abs_m_bound : (m : ℝ) ≤ B := h_applied_12.trans h_equivariant_perm
  have d_pow_d_pos : ∀ p : ℕ, p ≤ c' → B ^ p ≤ B ^ c' := fun p hp => pow_le_pow_right₀ hB1 hp
  have kernel_nonzero : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.gaussian_sum_one_dim_bound
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := kernel_nonzero
  have h_lo_bounded : sc.lo ≤ sc.Y := ((sc.scaled_component_has P₀ hP₀).1).trans (sc.scaled_component_has P₀ hP₀).2
  have h_lo_nonneg_2 : 0 < sc.lo := lt_of_lt_of_le (by positivity) hlo
  have log_b_nonneg : (c' : ℝ) * Real.log B ≤ ℓ := by
    rw [← Real.log_pow]
    calc Real.log (B ^ c') ≤ Real.log sc.Y := Real.log_le_log (by positivity) (hlo.trans h_lo_bounded)
      _ ≤ ℓ := h_log_y_eq
  have h_log_ge_one_3 : 1 ≤ Real.log B := by
    have h1 : Real.exp 1 ≤ B := by linarith [Real.exp_one_lt_d9, sc.sc_T_lower_bound]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) h1
  have sieve_param : (10 : ℝ) ^ 6 ≤ (c' : ℝ) := by exact_mod_cast h_pow_ineq_5
  have cone_element : 200 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left h_log_ge_one_3 (by positivity : (0 : ℝ) ≤ c')
    linarith
  have h_log_finrank_le : ∀ p : ℕ, p ≤ c' → (p : ℝ) * Real.log B ≤ ℓ := fun p hp =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)).trans log_b_nonneg
  set ev := Real.exp ((L : ℝ) * g.η) with homogeneous_form_eval_diophantine_approximation_main_2
  have f_eval_zero : 0 < ev := Real.exp_pos _
  have h_lub_bound : (m : ℝ) ^ c' ≤ ev := hypothesis_ref
  set wd := g.β * ev * (m : ℝ) ^ (40 * κ + 2) with h_wd_eq
  have h_nonneg_val_2 : 0 < wd := mul_pos (mul_pos beta_ne_zero f_eval_zero) (pow_pos hm0 _)
  have h_ratfunc_eval : ev ≤ Real.exp (g.K * g.η) := by
    have h1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hm1)
        (one_le_pow₀ (n := 40 * κ + 2) hm1)
      linarith
    have h2 : g.β * ev ≤ g.β * Real.exp (g.K * g.η) :=
      calc g.β * ev = g.β * ev * 1 := by ring
        _ ≤ g.β * ev * (4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * ((m : ℝ) ^ 2 * wd) := by rw [h_wd_eq]; ring
        _ ≤ _ := htop
    exact le_of_mul_le_mul_left h2 beta_ne_zero
  have h_ev_prop : ev ≤ sc.T := h_ratfunc_eval.trans k_eta_bound
  have h_sq_mul_le_b : 4 * ((m : ℝ) ^ 2 * wd) ≤ B := htop.trans (mul_le_mul_of_nonneg_left k_eta_bound beta_ne_zero.le)
  set S := (m : ℝ) ^ (40 * κ) with hS
  have hS0 : 0 < S := pow_pos hm0 _
  have h_mem_filter_5 : (m : ℝ) ≤ S := le_self_pow₀ hm1 (by omega)
  have hSB : S ≤ B ^ (40 * κ) := pow_le_pow_left₀ hm0.le h_abs_m_bound _
  have hX : 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B ^ (40 * κ + 1) :=
    calc 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B * B ^ (40 * κ) :=
          mul_le_mul h_sq_mul_le_b hSB hS0.le hB0.le
      _ = B ^ (40 * κ + 1) := by ring
  have hXκ : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ B ^ c' := by
    refine (pow_le_pow_left₀ (by positivity) hX κ).trans ?_
    rw [← pow_mul]
    exact d_pow_d_pos _ integral_valued_implies_bounded_denominator
  have h_log_le_4 : Real.log S ≤ ℓ := by
    rw [hS, Real.log_pow]
    refine le_trans ?_ (h_log_finrank_le (40 * κ) (by omega))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hm0 h_abs_m_bound) (by positivity)
  set G := B ^ (2000 * κ) with hG
  have h_log_nonneg_28 : Real.log G ≤ ℓ := by
    rw [hG, Real.log_pow]
    exact h_log_finrank_le _ (by omega)
  set k := m ^ a with hk
  have h_k_le_d : (k : ℝ) = (m : ℝ) ^ a := by rw [hk]; push_cast; ring
  have hA1 : m ^ 6 < 2 ^ (Nat.log 2 (m ^ 6) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hA2 : 2 ^ Nat.log 2 (m ^ 6) ≤ m ^ 6 := Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega))
  have coeff_map_3 : 2 ^ (Nat.log 2 (m ^ 6) + 1) ≤ 2 * m ^ 6 := by rw [pow_succ]; linarith
  refine ⟨Nat.log 2 (m ^ 6) + 1, k, S, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_local_property : S ^ κ ≤ (k : ℝ) := by
      rw [h_k_le_d, hS, ← pow_mul]
      exact pow_le_pow_right₀ hm1 kappa_times_a_bound
    have hq_inv : ∀ P ∈ sc.ω.S, (0 : ℝ) < (P : ℝ) := fun P hP =>
      lt_of_lt_of_le h_lo_nonneg_2 (sc.scaled_component_has P hP).1
    exact
      { main_hypothesis_implies_ultrafilter_growth := ⟨by linarith, by
            rw [hS, hG, ← pow_mul]
            calc (m : ℝ) ^ (40 * κ * 50) ≤ B ^ (40 * κ * 50) := pow_le_pow_left₀ hm0.le h_abs_m_bound _
              _ = B ^ (2000 * κ) := by ring,
          h_log_nonneg_28.trans (h_p_adic_exp.trans h_mem_filter_5), by
            rw [hG, ← pow_mul]
            exact (d_pow_d_pos _ hq3).trans hΛ⟩
        m_ge := hm
        ell_lower_bound_2 := cone_element
        power_bound_3 := by
          have h1 : 200 * ℓ ≤ ℓ ^ 2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right cone_element (by linarith)
          calc (200 * ℓ) ^ κ ≤ (ℓ ^ 2) ^ κ := pow_le_pow_left₀ (by linarith) h1 κ
            _ = ℓ ^ (2 * κ) := by rw [← pow_mul]
            _ ≤ ℓ ^ (40 * κ + 2) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ m := h_continuous
        kappa_lower_bound := hκ
        s_lower_bound_2 := le_refl _
        log_s_le_l := h_log_le_4
        log_g_le_l := h_log_nonneg_28
        h_log_bound_17 := fun P hP => (Real.log_le_log (hq_inv P hP) (sc.scaled_component_has P hP).2).trans h_log_y_eq
        thin := by
          intro P hP
          obtain ⟨h1, h2⟩ := volume_real_thin_eq P hP
          refine ⟨h1, h2.trans ?_⟩
          have hST : S ^ κ ≤ sc.T ^ c' := by
            rw [hS, ← pow_mul]
            exact power_monotone_bound _ _ q_le_q_pow_ten
          have hinv : (sc.T ^ c')⁻¹ ≤ (S ^ κ)⁻¹ := inv_anti₀ (pow_pos hS0 _) hST
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        h_sieve_bound := hXκ.trans (hlo.trans hfl.le)
        parameter_bound := hXκ.trans hΛ
        h_bound_5 := (pow_le_pow_left₀ (by positivity) h_sq_mul_le_b 4).trans (pow_le_pow_right₀ hB1 (by omega))
        eta_power_le_beta := by
          show (S * ev) ^ κ ≤ g.β
          have h1 : S * ev ≤ sc.T ^ (40 * κ + 1) := by
            rw [pow_succ]
            exact mul_le_mul (power_monotone_bound _ _ le_rfl) h_ev_prop f_eval_zero.le (by positivity)
          refine (pow_le_pow_left₀ (by positivity) h1 κ).trans ?_
          rw [← pow_mul]
          exact h_cd_positive _ integral_valued_implies_bounded_denominator
        cur_k_pow_60_le_T := h_local_property
        size_bound_4 := by
          show 2 * ((m : ℝ) * wd) ≤ (k : ℝ) * (g.β * ev)
          rw [h_k_le_d]
          have h1 : 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) ≤ (m : ℝ) ^ a :=
            calc 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 4) := by ring
              _ ≤ (m : ℝ) ^ a := pow_le_pow_right₀ hm1 h_kappa_bound
          calc 2 * ((m : ℝ) * wd) = 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [h_wd_eq]; ring
            _ ≤ (m : ℝ) ^ a * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        exp_bound_2 := by
          show 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ ev
          rw [h_k_le_d]
          calc 8 * (m : ℝ) ^ a * (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ a * (m : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                  (by positivity)
            _ = (m : ℝ) ^ (a + 3) := by ring
            _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 six_fifths_q_le_pow5
            _ ≤ ev := h_lub_bound
        wd_bound := by
          show 6 * ((m : ℝ) ^ 2 * wd) ≤ ev * (g.β * ev)
          have h1 : 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) ≤ ev :=
            calc 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 2 + 3) := by ring
              _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 coeff_le_scaled
              _ ≤ ev := h_lub_bound
          calc 6 * ((m : ℝ) ^ 2 * wd) = 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [h_wd_eq]; ring
            _ ≤ ev * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        kappa_constraint := by
          show (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
          rw [h_k_le_d, hS]
          calc (m : ℝ) ^ a * ((m : ℝ) ^ a * (m : ℝ) ^ (40 * κ)) ^ κ
              = (m : ℝ) ^ (a + (a + 40 * κ) * κ) := by ring
            _ ≤ sc.T ^ (a + (a + 40 * κ) * κ) := power_monotone_bound _ _ le_rfl
            _ ≤ g.β := h_cd_positive _ norm_inv_two_rat_le_one
        h_eta_bound_5 := le_refl _
        top_le := htop
        eta_bound_5 := hη.trans (inv_anti₀ (pow_pos hm0 _) (pow_le_pow_right₀ hm1 (by omega)))
        bound_A_jR_ge_R := by exact_mod_cast hA1.le
        infl_bound_via_A := by exact_mod_cast coeff_map_3
        L_pos := by
          rcases Nat.eq_zero_or_pos L with h0 | h0
          · exfalso
            have h1 : ev = 1 := by rw [homogeneous_form_eval_diophantine_approximation_main_2, h0]; simp
            have h2 : (m : ℝ) ≤ 1 := monic_map_eq.trans (h_lub_bound.trans h1.le)
            linarith
          · exact h0 }
  · rw [hS, ← pow_mul]
    exact pow_le_pow_right₀ hm1 h_six_q_pow_pos
  · show sc.τ ≤ S⁻¹ ^ 20
    have he0 := sc.chain_edge_lengths_positive
    have h_ramification_tower : sc.e / sc.T ≤ 1 := by
      rw [div_le_one valuation_subring_integral]
      linarith [sc.degree_bound_under_map_over_morphism, (div_le_one valuation_subring_integral).mpr analytic_approx_3, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_le_bound_2
      _ ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_ramification_tower (by norm_num)
      _ ≤ sc.e := div_le_self he0.le analytic_approx_3
      _ ≤ (sc.T ^ c')⁻¹ := he
      _ ≤ (S ^ 20)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          rw [hS, ← pow_mul]
          exact power_monotone_bound _ _ hq4
      _ = S⁻¹ ^ 20 := by rw [inv_pow]
  · exact he.trans (inv_anti₀ (by positivity) (power_monotone_bound _ _ (by omega)))
  · intro rho_image_in_ball hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have h_diag := (sc.scaled_component_has P hP).2
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    refine le_trans ?_ hq
    exact mul_le_mul (pow_le_pow_left₀ hP0 h_diag _) hXκ (by positivity)
      (pow_nonneg (by linarith [h_lo_nonneg_2, h_lo_bounded]) _)
  · intro q hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have h_diag := (sc.scaled_component_has P hP).2
    refine le_trans ?_ hq
    rw [pow_one]
    exact mul_le_mul h_diag hXκ (by positivity) (by linarith [h_lo_nonneg_2])

end additive_combinatorics_sieve
