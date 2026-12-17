module
public import Proofs.sieve_parameter_context

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

namespace additive_combinatorics_sieve
open entropy_decomposition_determinant

theorem parameter_refinement_existence (c₁ : ℕ) (hc₁ : 1 ≤ c₁) :
    ∃ c : ℕ, ∀ (sc : sieve_parameter_context) (g : Parameters), parameter_constraints_main_result_estimates c sc g → ∃ sc' : sieve_parameter_context,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 20 ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ parameter_constraints_main_result_estimates c₁ sc' g := by
  refine ⟨900 * c₁ + 100, fun sc g hR => ?_⟩
  obtain ⟨⟨he, hτ⟩, hK, exp_nilpotent_intertiner, h_bound_114, term_sytkvn, h_beta_lattice, hlo, volume_real_thin_eq, hY⟩ := hR
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx_3
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ analytic_approx_3 h
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_bound_114
  have beta_ne_zero : (0 : ℝ) < g.β := g.beta_pos_x
  have h_product_ge_one : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_finrank_mono : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ h_product_ge_one h
  have h1 : (sc.T ^ 20) ^ c₁ ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) h_bound_114
  have h2 : (sc.T ^ 20) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) h_bound_114
  have h3 : ((sc.T ^ 20) ^ c₁) ^ 2 ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have h_g3_fixed : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul]; exact hmono (by omega)
  have h_pow_bound_21 : g.β * sc.T ^ 40 ≤ (g.β * sc.T) ^ 40 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ one_le_exp_beta (by norm_num)
  have h_beta_t_pow_bound : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ one_le_exp_beta (by norm_num)
  have h4 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by gcongr
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ _ := h_finrank_mono (by omega)
  have h5 : ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 = (g.β * sc.T ^ 40) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul, ← pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ 40) ^ (20 * c₁) := by gcongr
      _ = (g.β * sc.T) ^ (40 * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := h_finrank_mono (by omega)
  have h_t_le_sq : sc.T ≤ sc.T ^ 20 := le_self_pow₀ analytic_approx_3 (by norm_num)
  have hX1 : (1 : ℝ) ≤ (sc.T ^ 20) ^ c₁ := one_le_pow₀ (one_le_pow₀ analytic_approx_3)
  have h_log_height_nonneg_3 : (0 : ℝ) < (sc.T ^ 20) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have h_norm_le_t : sc.T ^ 20 ≤ (sc.T ^ 20) ^ c₁ := le_self_pow₀ (one_le_pow₀ analytic_approx_3) (by omega)
  have h_min_spec : 0 ≤ sc.G := le_trans (by linarith [sc.sc_T_lower_bound]) sc.t_upper_bound
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have h_pow_pos_2 : (0 : ℝ) < sc.T ^ (900 * c₁ + 100) := pow_pos valuation_subring_integral _
  have hinv : sc.T ^ (900 * c₁ + 100) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ h_pow_pos_2 he0]; exact he
  have hYX : ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (900 * c₁ + 100) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have h_t_pow_le_max : sc.T ^ 20 ≤ max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ 20 ≤ g.β * sc.T ^ 20 := le_mul_of_one_le_left (by positivity) one_le_exp_beta
      _ ≤ (g.β * sc.T ^ 20) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := 20) analytic_approx_3]) (by omega)
  have h_loc_component : g.β⁻¹ ≤ (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 := by
    have : (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 = ((sc.T ^ 20) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) / ((sc.T ^ 20) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans h_beta_lattice
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.scale_bound
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ 20) ^ c₁ * sc.G * (sc.T ^ 20) ^ c₁ * sc.e = sc.G * (((sc.T ^ 20) ^ c₁) ^ 2 * sc.e) := by ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : sieve_parameter_context :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ 20, e := ((sc.T ^ 20) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁), lo := sc.lo, Y := sc.Y,
      scaled_component_has := sc.scaled_component_has, n_at_least_one := sc.n_at_least_one, log_bound_13 := sc.log_bound_13.trans h_t_le_sq,
      sc_T_lower_bound := sc.sc_T_lower_bound.trans h_t_le_sq, t_upper_bound := h_t_pow_le_max, chain_edge_lengths_positive := inv_pos.mpr h_log_height_nonneg_3,
      degree_bound_under_map_over_morphism := by rw [one_div]; exact inv_anti₀ (by positivity) h_norm_le_t, tau_positive := inv_pos.mpr beta_ne_zero,
      tau_le_bound_2 := h_loc_component, scale_bound := hΛ }
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, h1, h4.trans term_sytkvn, h4.trans h_beta_lattice, hlo, ?_, hY⟩⟩
  · show (sc.T ^ 20) ^ c₁ * sc.e ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    have nonzero_on_ball : (sc.T ^ 20) ^ c₁ ≠ 0 := h_log_height_nonneg_3.ne'
    calc (sc.T ^ 20) ^ c₁ * sc.e = ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e * ((sc.T ^ 20) ^ c₁)⁻¹ := by
          first | (field_simp; ring) | field_simp
      _ ≤ 1 * ((sc.T ^ 20) ^ c₁)⁻¹ := by gcongr
      _ = ((sc.T ^ 20) ^ c₁)⁻¹ := one_mul _
  · exact hK.trans h_t_le_sq
  · exact exp_nilpotent_intertiner.trans h_t_le_sq
  · intro P hP
    obtain ⟨ha, hb⟩ := volume_real_thin_eq P hP
    refine ⟨ha, hb.trans ?_⟩
    gcongr

end additive_combinatorics_sieve
