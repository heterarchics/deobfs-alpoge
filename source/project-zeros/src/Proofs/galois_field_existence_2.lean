module

public import Proofs.weight_sieve_construction
public import Proofs.siegel_lemma_conditions
public import Proofs.sieve_certificate
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.bijective_pairing_hypotheses
public import Proofs.pigeonhole_mod_lift
public import Proofs.zmod_equidistribution_projection
public import Proofs.geometric_grid_existence
public import Proofs.geometric_grid_partition

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.galois_field_main_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix

theorem main_existence_theorem_galois_field_main_existence (hH : uniform_nonempty_property) : ∃ h_threshold : ℕ, ∀ ce : ℕ, h_threshold ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (h η : ℝ) (σ : Type) [Fintype σ]
      (q q₁ q₁' q₂ q₃ : ℕ) (a b : σ → grid_function_type) (m r : ℕ) (k₀ : ℤ) (D R o e U δ δ₁ cost_structure h_cost em : ℝ),
    hypotheses ce c Θ B x sc h η σ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ cost_structure h_cost em →
    ∀ (α : σ) (Q : ℕ) [NeZero Q], (q₃ : ℝ) ≤ Q → (Q : ℝ) ≤ q → Nonempty (w.field_sieve_data sc Q ((b α).iterative_join h η)) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.main_existence_theorem_geometric_grid_existence hH ce
  refine ⟨cF + 3, fun c hc => ?_⟩
  intro Θ B x w sc h η σ _ q q₁ q₁' q₂ q₃ a b m r k₀ D R o e U δ δ₁ cost_structure h_cost em hy α Q _ h_quotient_prop hQq
  have hS := hy.transcendental_adjoin_dedekind_finite
  have hst := hy.step
  have analytic_approx : 1 ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : 0 < sc.T := by linarith
  have hη : 0 < η := hst.coeff_at_shifted_index
  have eta_bound : η ≤ 1 / 50 := by linarith [hst.eta_le_s_neg_three]
  have hh : 0 < h := lt_of_lt_of_le (pow_pos valuation_subring_integral c) hS.t_pow_le_h
  have h_mem_t : 1 ≤ h := le_trans (one_le_pow₀ analytic_approx) hS.t_pow_le_h
  have one_le_ht : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_mem_t analytic_approx
  have hΘ : 100 ≤ Θ := hst.ge
  have theta_cubed_bound : Θ ^ 3 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by linarith) (by omega : 3 ≤ c)) hst.pow_le
  have h_poly_ineq_5 : Θ ^ 3 = Θ * (Θ * Θ) := by ring
  have term_vyzblb : 100 * Θ ≤ Θ * Θ := mul_le_mul_of_nonneg_right hΘ (by linarith)
  have h_norm_sq_bound_9 : 100 * (Θ * Θ) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_right hΘ (by positivity)
  have h_scaled_bound_le_threshold : Θ ≤ sc.T := by nlinarith
  have transition_matrix_existence : (k₀ : ℝ) ≤ 0 := by exact_mod_cast hy.k_nonpositive
  set k₁ : ℤ := ⌈Real.log 2 / η⌉ with hk₁
  have hb := hy.h_valid_encoding_5 α
  obtain ⟨hsr, padic_val_bound, h_main_implication_2, -⟩ := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.partition_grid_properties (b α) hb hh hη eta_bound
  set g := spectral_character_approximation.canonical_submodule_pair.geometric_grid_existence.geometric_grid_config hh hη eta_bound k₀ k₁ with hg
  have hβ : g.β = h * Real.exp (k₀ * η) := rfl
  have fourier_parity : Real.exp (k₀ * η) ≤ 1 := by
    calc Real.exp (k₀ * η) ≤ Real.exp 0 := Real.exp_le_exp.2 (mul_nonpos_of_nonpos_of_nonneg transition_matrix_existence hη.le)
      _ = 1 := Real.exp_zero
  have product_le_theta : 1 ≤ Real.exp (k₀ * η) * Θ := by
    have e1 : Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) = 1 := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (k₀ * η) * Real.exp (-(k₀ * η)) := e1.symm
      _ ≤ Real.exp (k₀ * η) * Θ := mul_le_mul_of_nonneg_left hy.exp_neg_keta_le_three_pow (Real.exp_pos _).le
  have prime_factor_result : 0 < g.β := g.beta_pos_x
  have quot_bound : g.β ≤ h := by
    rw [hβ]
    calc h * Real.exp (k₀ * η) ≤ h * 1 := mul_le_mul_of_nonneg_left fourier_parity hh.le
      _ = h := mul_one h
  have h_remaining_18 : h ≤ g.β * Θ := by
    rw [hβ]
    calc h = h * 1 := (mul_one h).symm
      _ ≤ h * (Real.exp (k₀ * η) * Θ) := mul_le_mul_of_nonneg_left product_le_theta hh.le
      _ = h * Real.exp (k₀ * η) * Θ := by ring
  have h_le_scaled : h ≤ sc.T * g.β := by
    calc h ≤ g.β * Θ := h_remaining_18
      _ ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h_scaled_bound_le_threshold prime_factor_result.le
      _ = sc.T * g.β := mul_comm _ _
  have beta_in_t : g.β * sc.T ≤ h * sc.T := mul_le_mul_of_nonneg_right quot_bound valuation_subring_integral.le
  have power_le_rfl : (g.β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by positivity) beta_in_t cF).trans (pow_le_pow_right₀ one_le_ht (by omega))
  have k1_nonneg : 0 ≤ k₁ := Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le)
  have degree_le_x : 0 ≤ k₁ - k₀ := by have := hy.k_nonpositive; omega
  have hKr : (((k₁ - k₀).toNat : ℕ) : ℝ) = (k₁ : ℝ) - k₀ := by
    have h1 := Int.toNat_of_nonneg degree_le_x
    exact_mod_cast h1
  have ceil_upper_bound : (k₁ : ℝ) < Real.log 2 / η + 1 := Int.ceil_lt_add_one _
  have linear_le_tower := Real.log_two_lt_d9
  have h_log_two_2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have k_one_le_theta : (k₁ : ℝ) ≤ Θ + 1 := by
    have log_height_division_bound : Real.log 2 / η ≤ η⁻¹ := by
      rw [div_eq_mul_inv]
      have : Real.log 2 ≤ 1 := by linarith
      nlinarith [inv_pos.2 hη]
    linarith [hst.eta]
  have h_k1_eta_le_one : (k₁ : ℝ) * η ≤ 1 := by
    have h1 := mul_lt_mul_of_pos_right ceil_upper_bound hη
    have e : (Real.log 2 / η + 1) * η = Real.log 2 + η := by field_simp
    linarith [hst.eta_le_s_neg_three]
  have h_transition_matrix : -((k₀ : ℝ) * η) ≤ Θ := by
    linarith [Real.add_one_le_exp (-((k₀ : ℝ) * η)), hy.exp_neg_keta_le_three_pow]
  have h_neg_k_bound : -(k₀ : ℝ) ≤ Θ * Θ := by
    have e : -(k₀ : ℝ) = -((k₀ : ℝ) * η) * η⁻¹ := by
      rw [neg_mul, mul_assoc, mul_inv_cancel₀ hη.ne', mul_one]
    rw [e]
    calc -((k₀ : ℝ) * η) * η⁻¹ ≤ Θ * η⁻¹ := mul_le_mul_of_nonneg_right h_transition_matrix (inv_pos.2 hη).le
      _ ≤ Θ * Θ := mul_le_mul_of_nonneg_left hst.eta (by linarith)
  have opaque_proposition_trivial_proof : ((g.K : ℕ) : ℝ) ≤ sc.T := by
    show (((k₁ - k₀).toNat : ℕ) : ℝ) ≤ sc.T
    rw [hKr]
    linarith
  have k_exp_bound : Real.exp ((g.K : ℕ) * g.η) ≤ sc.T := by
    show Real.exp ((((k₁ - k₀).toNat : ℕ) : ℝ) * η) ≤ sc.T
    rw [hKr, sub_mul, sub_eq_add_neg, Real.exp_add]
    have h1 : Real.exp ((k₁ : ℝ) * η) ≤ 3 := by
      calc Real.exp ((k₁ : ℝ) * η) ≤ Real.exp 1 := Real.exp_le_exp.2 h_k1_eta_le_one
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    calc Real.exp ((k₁ : ℝ) * η) * Real.exp (-((k₀ : ℝ) * η)) ≤ 3 * Θ :=
          mul_le_mul h1 hy.exp_neg_keta_le_three_pow (Real.exp_pos _).le (by norm_num)
      _ ≤ sc.T := by linarith
  have h_bound_122 : sc.T ^ cF ≤ g.β := by
    have h1 : sc.T ^ cF * Θ ≤ g.β * Θ := by
      calc sc.T ^ cF * Θ ≤ sc.T ^ cF * sc.T := mul_le_mul_of_nonneg_left h_scaled_bound_le_threshold (by positivity)
        _ = sc.T ^ (cF + 1) := (pow_succ _ _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
        _ ≤ h := hS.t_pow_le_h
        _ ≤ g.β * Θ := h_remaining_18
    exact le_of_mul_le_mul_right h1 (by linarith)
  have hW : integral_section_main cF sc g sc.T := by
    refine ⟨opaque_proposition_trivial_proof, k_exp_bound, h_bound_122, power_le_rfl.trans hS.lower_endpoint_bound, power_le_rfl.trans hS.scale_bound, hS.lo_is_nat_floor, ?_, hS.Y_sandwich_bound⟩
    intro P hP
    obtain ⟨hl, hr⟩ := hS.thin P hP
    refine ⟨hl, hr.trans ?_⟩
    have : (sc.T ^ c)⁻¹ ≤ (sc.T ^ cF)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ analytic_approx (by omega))
    gcongr
  have hτ : g.β⁻¹ ≤ sc.τ := by
    refine le_trans ?_ hS.h_bound_le_tau
    rw [inv_eq_one_div, div_le_iff₀ prime_factor_result]
    calc (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh.ne').symm
      _ ≤ h⁻¹ * (sc.T * g.β) := mul_le_mul_of_nonneg_left h_le_scaled (inv_pos.2 hh).le
      _ = sc.T * h⁻¹ * g.β := by ring
  have hm : r ≤ sc.n := by exact_mod_cast hy.r_le
  have decreasing_sequence : decreasing_truncated_sequence_prop sc.n ((b α).iterative_join h η) :=
    ⟨hsr.1, hsr.2.1, hsr.2.2.1, fun j hj => hsr.2.2.2 j (hm.trans hj)⟩
  have hY : 0 ≤ sc.Y ^ sc.n := by
    obtain ⟨well_typed_assignment, h_t_2⟩ :=
      Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    have h_lo_bounded : sc.lo ≤ sc.Y := ((sc.scaled_component_has well_typed_assignment h_t_2).1).trans (sc.scaled_component_has well_typed_assignment h_t_2).2
    have h_lo_nonneg_2 : 0 ≤ sc.lo := le_trans (by positivity) hS.lower_endpoint_bound
    exact pow_nonneg (h_lo_nonneg_2.trans h_lo_bounded) _
  have h_y_eq_2 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    (mul_le_mul_of_nonneg_left power_le_rfl hY).trans (hy.q3_bound.trans h_quotient_prop)
  have h_log_height_nonneg_2 : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  have h_log_eq : Real.log Q ≤ sc.T :=
    ((Real.log_le_log h_log_height_nonneg_2 hQq).trans hy.log_q_le_t).trans h_scaled_bound_le_threshold
  exact hF w sc g hW (power_le_rfl.trans hS.threshold_bound_5) hS.minimal_poly_degree_equals_height hτ ((b α).iterative_join h η) Q decreasing_sequence h_main_implication_2 padic_val_bound h_y_eq_2 h_log_eq

end spectral_character_approximation.sieve_construction_estimates.bijective_pairing_existence.galois_field_main_existence
