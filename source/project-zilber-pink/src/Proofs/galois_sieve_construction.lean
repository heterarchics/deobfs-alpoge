module
public import Proofs.approximation_error_bounds
public import Proofs.parameter_refinement
public import Proofs.measurable_admissible_witness
public import Proofs.prime_power_partition
public import Proofs.independent_family_exists
public import Proofs.cone_value_lower_bounds
public import Proofs.disjoint_support_weighted_sum
public import Proofs.sieve_polynomial_bounds
import Proofs.event_probability_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space


set_option maxHeartbeats 800000 in
theorem main_iteration_step_field_galois_approximation_2 (hH : uniform_nonempty_property) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), parameter_constraints_main_result_estimates c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : flat_sequence g Lp), t.n ≤ sc.n → 0 < t.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) → ∀ k : ℕ,
    sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k → ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∃ (sc' : sieve_parameter_context) (L : modular_data_structure) (G₀ e₀ ε₀ κ : ℝ)
      (extended_configuration_data : ∀ r k, w.approximation_structure_field_sieve_construction sc'.ω (L.modulus_exponent_shifted k) sc'.n (t.trunc r).iterative_join G₀ G₀ e₀ sc'.τ ε₀)
      (to_real_block_matrix : ∀ r k, w.approximation_structure_field_sieve_construction sc'.ω (L.M k) sc'.n (t.trunc r).iterative_join G₀ G₀ e₀ sc'.τ ε₀),
      L.parameter_constraints_modular_lift_approximations c₁ sc' g t G₀ e₀ ε₀ ∧ L.q₀ = q₀ ∧ L.n = t.n ∧ 2 * L.b * L.n + L.b₀ = k ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (L.N : ℝ) ∧ (L.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (L.n : ℝ) * κ * sc.T ≤ 1 ∧ 40 * sc'.e * √sc'.T ≤ 1 / (2 * sc.T) ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * sc'.Y ^ sc'.n ≤ sc'.τ * (L.M 0 : ℝ) ∧
      (∀ r k (X : saturation_set → ZMod (L.modulus_exponent_shifted k)), proper_analytic_action_data X → p_adic_norm_formula ((extended_configuration_data r k).Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : saturation_set → Γ), Loc Z → H Z ≤ sc.T → ∀ r k (X : saturation_set → ZMod (L.M k)), proper_analytic_action_data X →
        -κ ≤ fin_sum_inclusion (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ((to_real_block_matrix r k).Y X)) ∧
      ∃ J' : w.field_sieve_data sc' (L.M 0) (t.trunc L.n).iterative_join, J'.Y = (to_real_block_matrix L.n 0).Y := by
  obtain ⟨cH, hF⟩ := existence_of_bound_c_for hH
  obtain ⟨C, hC⟩ : ∃ C, C = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * C + 5 := ⟨_, rfl⟩
  obtain ⟨aH, hom_component_ne_zero⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = aH + c₁ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = aH + a + 25 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (C₂ + d + aH + 2 * a + C + 5) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have h_sum_bound_23 : 200 * (C₂ + 5) ≤ c := by omega
  intro w sc g hR q₀ hq₀ Lp t alternative_bound_from_bundle_holds h_t_pos h_ball_bound_2 k height_product_bound_height_invariance_and_dependence valuation_bound_2
  obtain ⟨⟨he, term_kzinvj⟩, hK, k_eta_bound, h_bound_114, hlo, hΛ, term_fhrvmp, volume_real_thin_eq, h_bound_plus_kappa⟩ := hR
  have h_sc_lower_bound : 100 ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx_3 : 1 ≤ sc.T := by linarith
  obtain ⟨pow_le_self_2, poly_bounds, field_descent_to_polynomial, implies_chain_step⟩ := field_bound_chains.polynomial_bounds_for_large_T h_sc_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have one_le_exp_beta : 1 ≤ g.β := (one_le_pow₀ analytic_approx_3).trans h_bound_114
  have beta_ne_zero : 0 < g.β := by linarith
  have beta_in_t : 1 ≤ g.β * sc.T := by nlinarith
  have t_pow_le_truncation : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ analytic_approx_3 hm).trans h_bound_114
  have h_pow_bound_15 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ beta_in_t hm
  have of_target_result := field_bound_chains.lo_le_Y_and_seven_le_Y sc
  have h_r_bound_le_qy : 1 ≤ sc.Y := by linarith [of_target_result.2]
  have norm_eq_self_2 : (sc.n : ℝ) ≤ sc.T := field_bound_chains.n_leq_T sc
  have t_n_le_t : (t.n : ℝ) ≤ sc.T := (Nat.cast_le.2 alternative_bound_from_bundle_holds).trans norm_eq_self_2
  have last_component_6 : sc.T ≤ sc.T ^ a := le_self_pow₀ analytic_approx_3 (by omega)
  have h_t_le_sq : sc.T ≤ sc.T ^ 20 := le_self_pow₀ analytic_approx_3 (by norm_num)
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have iterated_tower_bounds_3 : sc.T ^ 2 ≤ sc.T ^ 20 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
  obtain ⟨b, b₀, b₁, hb1, hb₁, hb₀, v_b0_lt_one, hk, hu, h_u_tau_zero, evasion_condition, size_bound, hsize⟩ :=
    prime_power_partition C₂ q₀ (n := t.n) (n₁ := sc.n) (k := k) (T := sc.T ^ 20) (τ := g.β⁻¹) (Y := sc.Y)
      (β := g.β) alternative_bound_from_bundle_holds (by linarith) (hq₀.trans h_t_le_sq) (by positivity) (inv_le_one_of_one_le₀ one_le_exp_beta) one_le_exp_beta le_rfl h_r_bound_le_qy
      (by
        have h1 : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := field_bound_chains.power_bound_cs one_le_exp_beta valuation_subring_integral.le (by norm_num)
        have h2 : 20 * (10 * (C₂ + 5) * (t.n + 1)) ≤ c * (sc.n + 1) := by
          have := Nat.mul_le_mul h_sum_bound_23 (Nat.succ_le_succ alternative_bound_from_bundle_holds)
          linarith
        refine le_trans ?_ height_product_bound_height_invariance_and_dependence
        gcongr sc.Y ^ sc.n * ?_
        calc (g.β * sc.T ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1))
            ≤ ((g.β * sc.T) ^ 20) ^ (10 * (C₂ + 5) * (t.n + 1)) := by gcongr
          _ = (g.β * sc.T) ^ (20 * (10 * (C₂ + 5) * (t.n + 1))) := by rw [← pow_mul]
          _ ≤ (g.β * sc.T) ^ (c * (sc.n + 1)) := pow_le_pow_right₀ beta_in_t h2)
      (by
        rw [show 2 * k * (sc.n + 2) = k * (2 * (sc.n + 2)) by ring, pow_mul]
        calc (((q₀ : ℕ) : ℝ) ^ k) ^ (2 * (sc.n + 2)) ≤ (Real.exp sc.T) ^ (2 * (sc.n + 2)) := by gcongr
          _ = Real.exp (((2 * (sc.n + 2) : ℕ) : ℝ) * sc.T) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (sc.T ^ 20) := by
            refine Real.exp_le_exp.2 ?_
            push_cast
            have h3 : 2 * ((sc.n : ℝ) + 2) ≤ 3 * sc.T := by linarith
            calc 2 * ((sc.n : ℝ) + 2) * sc.T ≤ 3 * sc.T * sc.T := mul_le_mul_of_nonneg_right h3 valuation_subring_integral.le
              _ = 3 * sc.T ^ 2 := by ring
              _ ≤ sc.T ^ 20 := by nlinarith [sq_nonneg sc.T])
  obtain ⟨L, h_l_exists_3, h_good_structure_bound, surj_witness, obtain_surjective, struct_factor_bound_def, h_shift_integrality, -⟩ := modular_data_structure.integer_module_rank_bound q₀ b b₀ b₁ t.n ⌈sc.T ^ 8⌉₊ hb1 hb₁
    hb₀ v_b0_lt_one (fun _ : saturation_set => ()) (modular_update_probability.loc_const ())
  have hqm : ∀ m m' : ℕ, m ≤ m' → ((q₀ : ℕ) : ℝ) ^ m ≤ ((q₀ : ℕ) : ℝ) ^ m' := fun m m' h =>
    pow_le_pow_right₀ integral_valued_implies_bounded_denominator h
  have h_bound_16 : ∀ m, b₁ ≤ m → sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((q₀ : ℕ) : ℝ) ^ m := by
    intro m hm
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow]
      gcongr
      exact le_self_pow₀ one_le_exp_beta (by omega)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ C₂ := by
      have h3 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le one_le_exp_beta (analytic_approx_3.trans h_t_le_sq)
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, hom_component_ne_zero]
        _ ≤ (g.β * sc.T ^ 20) ^ C₂ := pow_le_pow_right₀ h3 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ C₂ := by gcongr
      _ ≤ ((q₀ : ℕ) : ℝ) ^ b₁ := size_bound
      _ ≤ ((q₀ : ℕ) : ℝ) ^ m := hqm _ _ hm
  have q_pow_m_bound : ∀ m, m ≤ k → ((q₀ : ℕ) : ℝ) ^ m ≤ Real.exp sc.T := fun m hm => (hqm _ _ hm).trans valuation_bound_2
  have b_le_b : b₁ ≤ b₀ := by omega
  have h_cast_left : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.modulus_exponent_shifted j : ℕ) : ℝ) ∧
      ((L.modulus_exponent_shifted j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [modular_data_structure.modulus_exponent_shifted, Nat.cast_pow, h_l_exists_3, h_good_structure_bound, surj_witness, struct_factor_bound_def]
    refine ⟨h_bound_16 _ (by omega), q_pow_m_bound _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j - 1) ≤ 2 * b * (t.n - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : b + 2 * b * (t.n - 1) ≤ 2 * b * t.n := by
      obtain ⟨m, hm⟩ : ∃ m, t.n = m + 1 := ⟨t.n - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring_nf
      omega
    omega
  have hM : ∀ j, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((L.M j : ℕ) : ℝ) ∧
      ((L.M j : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro j
    simp only [modular_data_structure.M, Nat.cast_pow, h_l_exists_3, h_good_structure_bound, surj_witness, struct_factor_bound_def]
    refine ⟨h_bound_16 _ (by omega), q_pow_m_bound _ ?_⟩
    rw [← hk]
    have h1 : 2 * b * (t.n - j) ≤ 2 * b * t.n := Nat.mul_le_mul_left _ (by omega)
    omega
  have omega1_relation : ((L.M 0 : ℕ) : ℝ) = ((q₀ : ℕ) : ℝ) ^ k := by
    simp only [modular_data_structure.M, Nat.cast_pow, h_l_exists_3, h_good_structure_bound, surj_witness, struct_factor_bound_def, Nat.sub_zero, hk]
  have h_pow_le_pow_17 : sc.T ^ 5 ≤ sc.T ^ a := pow_le_pow_right₀ analytic_approx_3 (by omega)
  have hn1 : (t.n : ℝ) + 1 ≤ 2 * sc.T := by linarith
  have h_inv_pow_le : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega))
  have apply_extension : 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * ((L.M 0 : ℕ) : ℝ) := by
    rw [omega1_relation, ← div_eq_inv_mul, le_div_iff₀ beta_ne_zero]
    have h1 : 10 * g.β ≤ g.β * sc.T := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) beta_ne_zero.le
    have h2 : c * (sc.n + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) := by gcongr
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) := by gcongr; exact le_self_pow₀ beta_in_t h2
      _ ≤ ((q₀ : ℕ) : ℝ) ^ k := height_product_bound_height_invariance_and_dependence
  have h_pow : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := field_bound_chains.power_bound_cs one_le_exp_beta valuation_subring_integral.le (by omega)
  have h_one_le_beta : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le one_le_exp_beta (analytic_approx_3.trans last_component_6)
  have h_map_eq : (g.β * sc.T ^ a) ^ (cH + 1) ≤ (g.β * sc.T) ^ (aH + a) := by
    calc (g.β * sc.T ^ a) ^ (cH + 1) ≤ ((g.β * sc.T) ^ a) ^ (cH + 1) := by gcongr
      _ = (g.β * sc.T) ^ (aH + a) := by rw [← pow_mul, hom_component_ne_zero]; ring_nf
  have h_pow_ineq_3 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + 2 * a) := by
    have h1 := h_map_eq
    have h2 : sc.T ^ a ≤ (g.β * sc.T) ^ a := by
      gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
    calc (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ (g.β * sc.T) ^ (aH + a) * (g.β * sc.T) ^ a := by
          gcongr
      _ = (g.β * sc.T) ^ (aH + 2 * a) := by rw [← pow_add]; ring_nf
  have h_t_le_bound : sc.T ≤ (g.β * sc.T ^ a) ^ (cH + 1) :=
    (last_component_6.trans (le_mul_of_one_le_left (by positivity) one_le_exp_beta)).trans (le_self_pow₀ h_one_le_beta (by omega))
  have inv_t_le_inv : (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ valuation_subring_integral last_component_6
  have h_beta_inv_bound : g.β⁻¹ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * (a + 1)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (t_pow_le_truncation _ (by omega))
  have power_bound_omega : ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc ((g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a) ^ 20 ≤ ((g.β * sc.T) ^ (aH + 2 * a)) ^ 20 := by
          gcongr
      _ = (g.β * sc.T) ^ (20 * (aH + 2 * a)) := by rw [← pow_mul]; ring_nf
      _ ≤ (g.β * sc.T) ^ c := h_pow_bound_15 _ (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let scale_params_3 : sieve_parameter_context := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.scaled_component_has, sc.n_at_least_one, sc.log_bound_13, sc.sc_T_lower_bound, h_t_le_bound, by positivity, inv_t_le_inv, by positivity, h_beta_inv_bound, power_bound_omega⟩
  have h_t20_pos : 0 < sc.T ^ 20 := by positivity
  have h_analyticity_2 : sc.T ^ 20 ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ analytic_approx_3 (by omega)
  have t_pow_bound : sc.T ^ 20 ≤ max sc.G ((g.β * sc.T) ^ d) := by
    refine le_max_of_le_right ?_
    calc sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
      _ ≤ (g.β * sc.T) ^ d := pow_le_pow_right₀ beta_in_t (by omega)
  have h_inv_t_bound_2 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / sc.T ^ 20 := by
    rw [one_div]; exact inv_anti₀ h_t20_pos h_analyticity_2
  have beta_inv_bound_2 : g.β⁻¹ ≤ ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 := by
    have h : ((sc.T ^ (20 * C))⁻¹ / sc.T ^ 20) ^ 4 = (sc.T ^ (4 * (20 * C + 20)))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_add, inv_pow, ← pow_mul']
    rw [h]
    exact inv_anti₀ (by positivity) (t_pow_le_truncation _ (by omega))
  have hee : sc.e ≤ (sc.T ^ (20 * C))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega)))
  have max_pow_le_lambda : (max sc.G ((g.β * sc.T) ^ d) / (sc.T ^ (20 * C))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * sc.T) ^ d) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have h2 : sc.T ^ (20 * C) ≤ (g.β * sc.T) ^ (20 * C) := by gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
      calc ((g.β * sc.T) ^ d * sc.T ^ (20 * C)) ^ 20 ≤ ((g.β * sc.T) ^ d * (g.β * sc.T) ^ (20 * C)) ^ 20 := by
            gcongr
        _ = (g.β * sc.T) ^ (20 * (d + 20 * C)) := by rw [← pow_add, ← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c := h_pow_bound_15 _ (by omega)
        _ ≤ sc.ω.Λ := hΛ
    · rw [max_eq_left h]
      refine le_trans ?_ sc.scale_bound
      have h_min_spec : 0 ≤ sc.G := by linarith [sc.t_upper_bound]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left h_min_spec sc.chain_edge_lengths_positive hee) 20
  let sc' : sieve_parameter_context := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * C))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ d), sc.lo,
    sc.Y, sc.scaled_component_has, sc.n_at_least_one, sc.log_bound_13.trans h_t_le_sq, sc.sc_T_lower_bound.trans h_t_le_sq, t_pow_bound, by positivity, h_inv_t_bound_2, by positivity,
    beta_inv_bound_2, max_pow_le_lambda⟩
  have h_power_bound_5 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← hom_component_ne_zero]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)
  have h_extra_34 : field_setup cH scale_params_3 g (sc.T ^ a) := by
    have h_power_ineq : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, hom_component_ne_zero]
        _ ≤ (g.β * sc.T) ^ c := h_pow_bound_15 _ (by omega)
    exact ⟨hK.trans last_component_6, k_eta_bound.trans last_component_6, h_power_bound_5.trans h_bound_114, h_power_ineq.trans hlo, h_power_ineq.trans hΛ, term_fhrvmp,
      field_bound_chains.monotone_in_zeta_sieve_polynomial_bounds volume_real_thin_eq (inv_anti₀ (by positivity) h_power_bound_5), h_bound_plus_kappa⟩
  have left_kernel_of_one_minus_eps : ∀ (q : ℕ) [NeZero q] (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.field_sieve_data scale_params_3 q (t.trunc r).iterative_join) := by
    intro q _ r h1 h2
    refine hF w scale_params_3 g (sc.T ^ a) last_component_6 le_rfl h_extra_34 (pow_le_pow_right₀ h_one_le_beta (by omega))
      (inv_anti₀ (by positivity) (h_power_bound_5.trans h_bound_114)) le_rfl _ q ?_ (CoefficientData.S_satisfies_additive_combinatorics_sieve _)
      (CoefficientData.S_bounded_by_one _) h1 h2
    refine CoefficientData.S_is _ fun i => ?_
    show min (t.amf_construction i) r - min (t.amf_construction (i + Lp)) r ≤ sc.n
    have h3 := t.anti (Nat.zero_le i)
    have h4 : t.amf_construction 0 = t.n := rfl
    omega
  let extended_configuration_data : ∀ r j, w.approximation_structure_field_sieve_construction sc'.ω (L.modulus_exponent_shifted j) sc'.n (t.trunc r).iterative_join ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (left_kernel_of_one_minus_eps (L.modulus_exponent_shifted j) r (h_cast_left j).1 (h_cast_left j).2)).toapproximation_structure_field_sieve_construction
  let to_real_block_matrix : ∀ r j, w.approximation_structure_field_sieve_construction sc'.ω (L.M j) sc'.n (t.trunc r).iterative_join ((g.β * sc.T ^ a) ^ (cH + 1))
      ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r j => (Classical.choice (left_kernel_of_one_minus_eps (L.M j) r (hM j).1 (hM j).2)).toapproximation_structure_field_sieve_construction
  have h_log_height_bound_11 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ d) :=
    le_max_of_le_right (h_map_eq.trans (pow_le_pow_right₀ beta_in_t (by omega)))
  have h_main_hypothesis_4 : L.parameter_constraints_modular_lift_approximations c₁ sc' g t ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ := by
    have h_pow_le_pow_11 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ analytic_approx_3 (by omega)
    have h_pow_bound_2 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
            gcongr; exact field_bound_chains.power_bound_cs one_le_exp_beta valuation_subring_integral.le (by norm_num)
        _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
        _ ≤ (g.β * sc.T) ^ c := h_pow_bound_15 _ (by omega)
    have one_le_t_pow_20 : 1 ≤ sc.T ^ 20 := analytic_approx_3.trans h_t_le_sq
    refine
      { jacobian_u_bound_exp := ⟨⟨?_, le_rfl⟩, hK.trans h_t_le_sq, k_eta_bound.trans h_t_le_sq, h_pow_le_pow_11.trans h_bound_114, h_pow_bound_2.trans hlo, h_pow_bound_2.trans hΛ,
          term_fhrvmp, field_bound_chains.monotone_in_zeta_sieve_polynomial_bounds volume_real_thin_eq (inv_anti₀ (by positivity) h_pow_le_pow_11), h_bound_plus_kappa⟩
        q_le_two_x := by rw [h_l_exists_3]; exact hq₀.trans h_t_le_sq
        n_eq := struct_factor_bound_def.symm
        discriminant_n_bound := by rw [struct_factor_bound_def]; exact alternative_bound_from_bundle_holds
        card_le := by show (L.n : ℝ) + 2 ≤ sc.T ^ 20; rw [struct_factor_bound_def]; linarith
        weight_formula_mid_range := by
          show Real.exp (Lp * g.η) ≤ ((L.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T ^ 20)
          rw [h_l_exists_3]
          refine h_ball_bound_2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          have := one_div_le_one_div_of_le valuation_subring_integral h_t_le_sq
          linarith
        tendsto_bound := by
          show (sc.T ^ 20) ^ c₁ ≤ (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ)
          rw [Nat.cast_pow, h_l_exists_3, h_good_structure_bound]
          exact (pow_le_pow_right₀ one_le_t_pow_20 (by omega)).trans hu
        cubic_bound_inequality_2 := by
          show 8 * ((L.n : ℝ) + 1) / (((L.q₀ : ℕ) ^ L.b : ℕ) : ℝ) ≤ g.β⁻¹
          rw [Nat.cast_pow, h_l_exists_3, h_good_structure_bound, struct_factor_bound_def]
          exact h_u_tau_zero
        exists_good_approximation := by
          intro P hP
          show 4 * ((L.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n / ((L.q₀ : ℕ) : ℝ) ^ L.b₁ ≤ g.β⁻¹ / 8
          rw [h_l_exists_3, obtain_surjective, struct_factor_bound_def, div_le_iff₀ (by positivity)]
          have h_diag : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
            pow_le_pow_left₀ (by positivity) (sc.scaled_component_has P hP).2 _
          have h1 : 4 * ((t.n : ℝ) + 1) * ((P : ℕ) : ℝ) ^ sc.n ≤ 4 * ((t.n : ℝ) + 1) * sc.Y ^ sc.n :=
            mul_le_mul_of_nonneg_left h_diag (by positivity)
          linarith
        cubic_bound_inequality_3 := by
          show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((L.q₀ : ℕ) : ℝ) ^ L.b₁
          rw [h_l_exists_3, obtain_surjective]
          refine le_trans ?_ size_bound
          gcongr
          · exact one_le_mul_of_one_le_of_one_le one_le_exp_beta one_le_t_pow_20
          · omega
        size_le := by
          show ((L.n : ℝ) + 2) * (2 * L.b * L.n + L.b + L.b₀ + L.b₁) * Real.log (L.q₀ : ℕ) ≤ sc.T ^ 20
          rw [struct_factor_bound_def, h_good_structure_bound, surj_witness, obtain_surjective, h_l_exists_3]
          exact hsize
        e_positive := by positivity
        share := by
          show ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ + (sc.T ^ (20 * C))⁻¹ / 2 ≤ 1 / 10
          rw [struct_factor_bound_def]
          have h1 : ((t.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ 1 / 20 := by
            rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
            linarith
          have h2 : (sc.T ^ (20 * C))⁻¹ ≤ 1 / 10 := by
            rw [one_div]
            exact inv_anti₀ (by norm_num) (by linarith)
          linarith
        cubic_bound_7 := by
          show 60 * ((L.n : ℝ) + 1) * (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * C))⁻¹
          rw [struct_factor_bound_def, ha, pow_add, mul_inv]
          have h1 : 60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹ ≤ 1 := by
            rw [← div_eq_mul_inv, div_le_one (by positivity)]
            linarith
          calc 60 * ((t.n : ℝ) + 1) * ((sc.T ^ (20 * C))⁻¹ * (sc.T ^ 5)⁻¹)
              = (sc.T ^ (20 * C))⁻¹ * (60 * ((t.n : ℝ) + 1) * (sc.T ^ 5)⁻¹) := by ring
            _ ≤ (sc.T ^ (20 * C))⁻¹ * 1 := by gcongr
            _ = (sc.T ^ (20 * C))⁻¹ := mul_one _
        g0_lower_bound := one_le_pow₀ h_one_le_beta
        log_ratio_bound := by
          show Real.log ((g.β * sc.T ^ a) ^ (cH + 1) / (sc.T ^ a)⁻¹) ≤ sc.T ^ 20
          rw [div_inv_eq_mul]
          have h1 : (g.β * sc.T ^ a) ^ (cH + 1) * sc.T ^ a ≤ sc.Y :=
            h_pow_ineq_3.trans ((h_pow_bound_15 _ (by omega)).trans (hlo.trans of_target_result.1))
          have h2 := Real.log_le_log (by positivity) h1
          have h3 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_r_bound_le_qy
          have h4 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.n_at_least_one
          have h5 : Real.log sc.Y ≤ sc.n * Real.log sc.Y := le_mul_of_one_le_left h3 h4
          linarith [sc.log_bound_13]
        cubic_bound_2 := by
          show 10 ^ 5 * ((L.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1) ≤
            max sc.G ((g.β * sc.T) ^ d)
          rw [struct_factor_bound_def]
          refine le_max_of_le_right ?_
          have h1 : 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 ≤ sc.T ^ 5 := by
            have h2 : ((t.n : ℝ) + 1) ^ 2 ≤ 4 * sc.T ^ 2 := by
              have := pow_le_pow_left₀ (by positivity) hn1 2
              linarith [show (2 * sc.T) ^ 2 = 4 * sc.T ^ 2 by ring]
            have h3 : 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 5 := by
              have h4 : 10 ^ 6 ≤ sc.T ^ 3 := by
                calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
                  _ ≤ sc.T ^ 3 := by gcongr
              calc 4 * 10 ^ 5 * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr; linarith
                _ = sc.T ^ 5 := by ring
            linarith
          have h5 : sc.T ^ 5 * sc.T ^ 20 ≤ (g.β * sc.T) ^ 25 := by
            rw [← pow_add]; gcongr; exact le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
          calc 10 ^ 5 * ((t.n : ℝ) + 1) ^ 2 * sc.T ^ 20 * (g.β * sc.T ^ a) ^ (cH + 1)
              ≤ sc.T ^ 5 * sc.T ^ 20 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ ≤ (g.β * sc.T) ^ 25 * (g.β * sc.T) ^ (aH + a) := by gcongr
            _ = (g.β * sc.T) ^ d := by rw [← pow_add, hd]; ring_nf }
    show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega))
  have cast_expansion_eq : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ analytic_approx_3
  have hsq : √(sc.T ^ 20) = sc.T ^ 10 := by
    rw [show sc.T ^ 20 = (sc.T ^ 10) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  refine ⟨sc', L, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, extended_configuration_data, to_real_block_matrix,
    h_main_hypothesis_4, h_l_exists_3, struct_factor_bound_def, by rw [h_good_structure_bound, struct_factor_bound_def, surj_witness]; exact hk, rfl, ?_, ?_, t_pow_le_truncation 20 (by omega), ?_, by positivity, ?_, ?_,
    rfl, rfl, rfl, rfl, h_t_le_sq, hee, le_max_left _ _, term_kzinvj, apply_extension, ?_, ?_, ?_⟩
  · rw [h_shift_integrality]; exact Nat.le_ceil _
  · rw [h_shift_integrality]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    linarith
  · show (sc.T ^ (20 * C))⁻¹ ≤ ((sc.T ^ 20) ^ 2)⁻¹
    rw [← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx_3 (by omega))
  · rw [struct_factor_bound_def]
    have h1 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ sc.T ^ a := by
      have h2 : 1600 * (t.n : ℝ) * sc.T ^ 2 ≤ 1600 * sc.T * sc.T ^ 2 := by gcongr
      have h3 : 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 5 := by
        have h4 := poly_bounds
        calc 1600 * sc.T * sc.T ^ 2 ≤ sc.T ^ 3 * sc.T ^ 2 := by gcongr
          _ = sc.T ^ 5 := by ring
      linarith
    calc 16 * (t.n : ℝ) * (100 * (sc.T ^ a)⁻¹ * sc.T) * sc.T = (1600 * (t.n : ℝ) * sc.T ^ 2) * (sc.T ^ a)⁻¹ := by
          ring
      _ ≤ sc.T ^ a * (sc.T ^ a)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · show 40 * (sc.T ^ (20 * C))⁻¹ * √(sc.T ^ 20) ≤ 1 / (2 * sc.T)
    rw [hsq, le_div_iff₀ (by positivity)]
    have h1 : 80 * sc.T ^ 11 ≤ sc.T ^ (20 * C) := by
      calc 80 * sc.T ^ 11 ≤ sc.T * sc.T ^ 11 := by gcongr; linarith
        _ = sc.T ^ 12 := by ring
        _ ≤ sc.T ^ (20 * C) := pow_le_pow_right₀ analytic_approx_3 (by omega)
    calc 40 * (sc.T ^ (20 * C))⁻¹ * sc.T ^ 10 * (2 * sc.T) = (80 * sc.T ^ 11) * (sc.T ^ (20 * C))⁻¹ := by ring
      _ ≤ sc.T ^ (20 * C) * (sc.T ^ (20 * C))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  · intro r j X hX
    exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.ball_bounds w _ hX
  · intro Γ Z one_point_weighted_sum_probabilistic_independence_bounds hH r j X hX
    rw [hermitian_trace_form_symmetric]
    exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.lower_bound_y_x_z w (Classical.choice (left_kernel_of_one_minus_eps (L.M j) r (hM j).1 (hM j).2)) hX one_point_weighted_sum_probabilistic_independence_bounds hH
  · exact main_construction_data_additive_combinatorics_sieve.field_sieve_data.scale_module w (sc' := sc')
      (Classical.choice (left_kernel_of_one_minus_eps (L.M 0) L.n (hM 0).1 (hM 0).2)) rfl rfl rfl rfl h_t_le_sq h_inv_pow_le h_log_height_bound_11 le_rfl apply_extension

end additive_combinatorics_sieve
