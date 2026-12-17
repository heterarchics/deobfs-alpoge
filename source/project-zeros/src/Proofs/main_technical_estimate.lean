module

public import Proofs.root_monotonicity_diophantine

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_technical_estimates

open additive_combinatorics_sieve

private theorem log_inequality_implies_power_inequality {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k m : ℕ)
    (h : (k : ℝ) * Real.log a ≤ (m : ℝ) * Real.log b) : a ^ k ≤ b ^ m := by
  rw [← Real.exp_log (pow_pos ha k), ← Real.exp_log (pow_pos hb m), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr h

set_option maxHeartbeats 800000 in
theorem main_technical_estimate_main_technical_estimates : ∀ c' : ℕ, ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e N : ℕ} {f : σ → ℕ}
      {D o ε : ℝ} {W : σ → ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
    (e : ℝ) * Real.log 2 ≤ witt_vector_root_data → (∀ α, 5 * sc.n ≤ f α) → (∀ α, f α + 2 * sc.n ≤ e) → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ α, 0 ≤ W α ∧ W α ≤ sc.n) →
    witt_vector_root_data ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (∀ α, (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ f α : ℕ) : ℝ)) ∧
      (∀ α, ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ)) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) * Real.log sc.T ≤
        Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ α, h * W α *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card σ * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        N * (D - h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) ∧
      (ε + η) + Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ ε + 2 * η := by
  intro c'
  refine ⟨0, 2, 30, by norm_num, fun ce _ => ⟨4000 * (c' + 12), ?_⟩⟩
  intro B x witt_vector_root_data Θ sc h η σ _ _ e N f D o ε W hx s hD0 h_threshold_bound_6 h_o_nonneg h_bound_127 hε0 epsilon_minus_one_mem h_sep mul_le_bound_3 h_grid_bound hf2 h_inner_product_bound_7 h_meet_step hW
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : 0 < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := s.step.ge
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_third_3 : Θ ^ (4000 * (c' + 12)) ≤ sc.T := s.step.pow_le
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans s.transcendental_adjoin_dedekind_finite.t_pow_le_h
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  have h_witness_24 : sc.T ≤ h * sc.T := le_mul_of_one_le_left valuation_subring_integral.le norm_le_one_2
  have complexification_tensor_lift : 1 ≤ Real.log (h * sc.T) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (h * sc.T) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have l_pos : 0 ≤ Real.log (h * sc.T) := by linarith
  have s_prop := s.log_bound_31
  push_cast at s_prop
  have h_ratio_bound_13 : (0 : ℝ) ≤ c' := Nat.cast_nonneg c'
  have h_sc_n_lower : (48000 : ℝ) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_left complexification_tensor_lift (by positivity : (0 : ℝ) ≤ 4000 * ((c' : ℝ) + 12))]
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by linarith
  have hn1 : (1 : ℝ) ≤ sc.n := by linarith
  have supported_by_k_3 : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    linarith [mul_le_mul_of_nonneg_right (by linarith : 2 * (c' : ℝ) + 1 ≤ 4000 * ((c' : ℝ) + 12)) l_pos]
  have h_log_le_6 : Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log valuation_subring_integral h_witness_24
  have h_log_abs_norm : Real.log sc.T ≤ Θ := h_log_le_6.trans s.step.hT
  have h_log_nonneg_30 : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_log_two_nonneg : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have h_log_four : 1 ≤ Real.log 4 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  obtain ⟨α₀⟩ := ‹Nonempty σ›
  have h_degree_ineq : 2 * sc.n ≤ e := by have := hf2 α₀; omega
  have e2_nonneg : 2 * (sc.n : ℝ) ≤ e := by exact_mod_cast h_degree_ineq
  have hnl : 2 * (sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right e2_nonneg (by linarith)
  have mul_le_linear_tower : 48000 * Real.log 2 ≤ (sc.n : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right h_sc_n_lower (by linarith)
  have e_lower_bound : 100 ≤ (e : ℝ) * Real.log 2 := by linarith
  have b_field : witt_vector_root_data ≤ Θ := s.w_le_theta
  have h_cc_nonzero : 0 < η := s.h_eta_pos_4
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have h_card_bound_59 : (Fintype.card σ : ℝ) ≤ Θ := s.step.names
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ h_defect_lower_bound).trans h_inner_product_bound_7
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := by linarith
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.rpow_pos_of_pos valuation_subring_integral _
  have power_in_span : ∀ k : ℕ, u ^ k = sc.T ^ ((k : ℝ) / 4000) := by
    intro k
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]
    congr 1; ring
  have h_mem_filter : sc.T = u ^ 4000 := by rw [power_in_span]; norm_num
  have hN2 : (N : ℝ) ≤ u ^ 2 := by
    have h2 : ((2 : ℕ) : ℝ) / 4000 = 1 / 2000 := by norm_num
    rw [power_in_span, h2]; exact h_meet_step
  have sqrt_eq_power : Real.sqrt sc.T = u ^ 2000 := by
    rw [Real.sqrt_eq_rpow, power_in_span]; congr 1; norm_num
  have hensel_iteration_witness : Θ ^ (c' + 12) ≤ u := by
    have h1 : (Θ ^ (c' + 12)) ^ 4000 ≤ u ^ 4000 := by
      rw [← pow_mul, ← h_mem_filter, show (c' + 12) * 4000 = 4000 * (c' + 12) by ring]; exact h_third_3
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h1
  have theta_pow_le_u : ∀ k : ℕ, k ≤ 12 → Θ ^ k ≤ u := fun k hk =>
    (pow_le_pow_right₀ h_defect_lower_bound (by omega)).trans hensel_iteration_witness
  have theta_le_u : Θ ≤ u := by simpa using theta_pow_le_u 1 (by norm_num)
  have h_pow_le_pow_56 : (100 : ℝ) ≤ u := h_theta_ge_100.trans theta_le_u
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have h_sq_le_4 : u ^ 2 ≤ sc.T := by rw [h_mem_filter]; exact pow_le_pow_right₀ hu1 (by norm_num)
  have hu2 : 100 * u ≤ u ^ 2 := by nlinarith
  have cons_le_sum_pairs : 0 < u⁻¹ := inv_pos.2 hu0
  have hv1 : u⁻¹ ≤ 1 / 100 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 100) h_pow_le_pow_56; linarith
  have hsN : Real.sqrt N ≤ u := by
    calc Real.sqrt N ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hN2
      _ = u := Real.sqrt_sq hu0.le
  have h_size_bound_4 : 1 ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hN1
  have hTi : 1 / sc.T = u⁻¹ ^ 4000 := by rw [h_mem_filter, one_div, inv_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    linarith
  · exact e_lower_bound
  ·
    by_cases h0 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y
    · linarith
    · push_neg at h0; linarith
  · exact (pow_le_pow_right₀ h_defect_lower_bound (by norm_num)).trans h_inner_product_bound_7
  · exact h_meet_step.trans (Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num))
  ·
    intro α
    have h_continuous_3 : sc.T ^ c' ≤ (4 : ℝ) ^ sc.n := by
      refine log_inequality_implies_power_inequality valuation_subring_integral (by norm_num) c' sc.n ?_
      linarith [mul_le_mul_of_nonneg_left h_log_le_6 h_ratio_bound_13, mul_nonneg h_ratio_bound_13 l_pos,
        mul_le_mul_of_nonneg_left h_log_four quadratic_form_real_part_nonnegativity]
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left h_continuous_3 (by positivity)
      _ = 20 ^ sc.n := by rw [← mul_pow]; norm_num
      _ ≤ 32 ^ sc.n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ = 2 ^ (5 * sc.n) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ f α := pow_le_pow_right₀ (by norm_num) (h_grid_bound α)
      _ = ((2 ^ f α : ℕ) : ℝ) := by push_cast; ring
  ·
    intro α
    have h4 : (h * sc.T) ^ (2 * c') ≤ (4 : ℝ) ^ sc.n := by
      refine log_inequality_implies_power_inequality (by positivity) (by norm_num) (2 * c') sc.n ?_
      push_cast
      linarith [mul_le_mul_of_nonneg_left h_log_four quadratic_form_real_part_nonnegativity, mul_nonneg h_ratio_bound_13 l_pos]
    calc ((2 ^ f α : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ 2 ^ f α * 4 ^ sc.n := by
          push_cast; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 ^ (f α + 2 * sc.n) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) (hf2 α)
      _ = ((2 ^ e : ℕ) : ℝ) := by push_cast; ring
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_defect_lower_bound) h_size_bound_4
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ u * u :=
          mul_le_mul (theta_pow_le_u 3 (by norm_num)) hsN (Real.sqrt_nonneg _) hu0.le
      _ = u ^ 2 := by ring
      _ ≤ sc.T := h_sq_le_4
  ·
    have h_dual_deriv_2 : D ≤ h * u := h_threshold_bound_6.trans (mul_le_mul_of_nonneg_left theta_le_u height_bound_with_discriminant_height_and_lattice_definitions.le)
    have h_nonneg_product_15 : (N : ℝ) * D ≤ u ^ 2 * (h * u) := mul_le_mul hN2 h_dual_deriv_2 hD0 (by positivity)
    have hu3 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ hu1
    have eta_in_interval : u ^ 4 ≤ u ^ 4000 := pow_le_pow_right₀ hu1 (by norm_num)
    have h_poly_ineq_2 : u ^ 3 + 1 ≤ u ^ 4000 := by
      linarith [mul_le_mul_of_nonneg_right h_pow_le_pow_56 (by positivity : (0 : ℝ) ≤ u ^ 3)]
    rw [h_mem_filter]
    linarith [mul_le_mul_of_nonneg_left h_poly_ineq_2 height_bound_with_discriminant_height_and_lattice_definitions.le]
  ·
    have h_le_inv_t : o ≤ u⁻¹ ^ 2000 := by
      rw [inv_pow, ← sqrt_eq_power, Real.sqrt_eq_rpow, ← Real.rpow_neg valuation_subring_integral.le]; exact h_bound_127
    have sqrt_n_bound : Real.sqrt N * o ≤ u * u⁻¹ ^ 2000 := mul_le_mul hsN h_le_inv_t h_o_nonneg hu0.le
    have hw : u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 := by
      rw [show u * u⁻¹ ^ 2000 = u⁻¹ ^ 1999 * (u * u⁻¹) by ring, mul_inv_cancel₀ hu0.ne', mul_one]
    have h_roots : u⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos h_cast_nonneg_4 10) (theta_pow_le_u 10 (by norm_num))
    have p1 : u⁻¹ ^ 1999 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one cons_le_sum_pairs.le (by linarith) (by norm_num)
    have p2 : u⁻¹ ^ 4000 ≤ u⁻¹ ^ 2 := pow_le_pow_of_le_one cons_le_sum_pairs.le (by linarith) (by norm_num)
    have two_pow_le_ack_three : u⁻¹ ^ 2 ≤ u⁻¹ * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left hv1 cons_le_sum_pairs.le
    rw [hTi]
    linarith
  · linarith [s.step.eta_le_s_neg_three]
  ·
    have b_mem_m : Real.sqrt (Fintype.card σ : ℝ) ≤ Θ / 10 := by
      have h1 : Real.sqrt (Fintype.card σ : ℝ) ≤ Real.sqrt Θ := Real.sqrt_le_sqrt h_card_bound_59
      have h2 := Real.mul_self_sqrt h_cast_nonneg_4.le
      have h3 := Real.sqrt_nonneg Θ
      nlinarith [sq_nonneg (Real.sqrt Θ - 10)]
    have hcast : Real.sqrt ((Fintype.card σ * N : ℕ) : ℝ) =
        Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N := by
      push_cast; exact Real.sqrt_mul (Nat.cast_nonneg _) _
    rw [hcast]
    have hs0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have h_theta_pow_nonneg : 0 ≤ Θ ^ 11 := by positivity
    have ceiling_quotient_formula : Θ ^ 11 * (Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt N) * Real.log sc.T ≤
        Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ := by
      apply mul_le_mul _ h_log_abs_norm h_log_nonneg_30 (by positivity)
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right b_mem_m hs0) h_theta_pow_nonneg
    have degree_formula_local_embedding_approximation : 100 * Θ ^ 3 ≤ Θ ^ 13 := by
      have : 100 ≤ Θ ^ 10 := h_theta_ge_100.trans (le_self_pow₀ h_defect_lower_bound (by norm_num))
      linarith [mul_le_mul_of_nonneg_left this (pow_pos h_cast_nonneg_4 3).le, show Θ ^ 13 = Θ ^ 3 * Θ ^ 10 by ring]
    linarith [mul_le_mul_of_nonneg_right degree_formula_local_embedding_approximation hs0, mul_nonneg (pow_pos h_cast_nonneg_4 13).le hs0]
  ·
    have h_log_norm_split : ∀ α, Real.log ((2 ^ f α : ℕ) : ℝ) = f α * Real.log 2 := by
      intro α; push_cast; exact Real.log_pow _ _
    have log_height_bound : ∀ α, h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
        h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n ≤
        h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      intro α
      rw [h_log_norm_split]
      have fiber_product_construction : h * W α * ((e : ℝ) * Real.log 2 - f α * Real.log 2 -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) -
          (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) =
          h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) := by ring
      have hnn : 0 ≤ h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * (sc.n - W α) :=
        mul_nonneg (mul_nonneg height_bound_with_discriminant_height_and_lattice_definitions.le (mul_nonneg (by positivity) l_pos)) (sub_nonneg.2 (hW α).2)
      linarith
    have key : h * (∑ α, W α * ((e : ℝ) - f α)) * Real.log 2 -
        (Fintype.card σ : ℝ) * (h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) ≤
        ∑ α, h * W α * ((e : ℝ) * Real.log 2 - Real.log ((2 ^ f α : ℕ) : ℝ) -
          (2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) := by
      calc _ = ∑ α, (h * (W α * ((e : ℝ) - f α)) * Real.log 2 -
            h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T)) * sc.n) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun α _ => log_height_bound α
    have hK := mul_le_mul_of_nonneg_left key valuation_bound_submodule_2
    have h_cast_mul : ((Fintype.card σ * N : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by push_cast; ring
    rw [h_cast_mul]
    have positive_lower : 0 < witt_vector_root_data := by linarith [s.h_lower_bound_31]
    have h_lift_solution : η ≤ (witt_vector_root_data ^ 2)⁻¹ := by
      have := s.eta_bound_7
      simp only [Nat.cast_ofNat] at this
      rwa [Real.rpow_neg positive_lower.le, Real.rpow_two] at this
    have h_e_eq_zero : 0 ≤ (e : ℝ) * Real.log 2 := by linarith
    have product_le_theta : ((e : ℝ) * Real.log 2) ^ 2 ≤ witt_vector_root_data ^ 2 := pow_le_pow_left₀ h_e_eq_zero mul_le_bound_3 2
    have h_dichotomy_right : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
      calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (witt_vector_root_data ^ 2)⁻¹ * witt_vector_root_data ^ 2 :=
            mul_le_mul h_lift_solution product_le_theta (sq_nonneg _) (inv_nonneg.2 (sq_nonneg _))
        _ = 1 := inv_mul_cancel₀ (pow_ne_zero 2 positive_lower.ne')
    have h_w_bound_2 : 1 ≤ (sc.n : ℝ) * sc.n := one_le_mul_of_one_le_of_one_le hn1 hn1
    have hP0 : 0 ≤ (Fintype.card σ : ℝ) * N * h := mul_nonneg (mul_nonneg (by positivity) valuation_bound_submodule_2) height_bound_with_discriminant_height_and_lattice_definitions.le
    have hA : (Fintype.card σ : ℝ) * N * h * ((2 * (c' : ℝ) + 1) * Real.log (h * sc.T) * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right supported_by_k_3 quadratic_form_real_part_nonnegativity) hP0
    have hB : (Fintype.card σ : ℝ) * N * h * (η * ((e : ℝ) * Real.log 2) ^ 2 * sc.n) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_dichotomy_right.trans hn1) quadratic_form_real_part_nonnegativity) hP0
    have eval_sum_result : 10 / ((e : ℝ) * Real.log 2) ≤ sc.n * sc.n := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_le_mul_of_nonneg_right h_w_bound_2 h_e_eq_zero]
    have hC : (Fintype.card σ : ℝ) * N * h * (10 / ((e : ℝ) * Real.log 2)) ≤
        (Fintype.card σ : ℝ) * N * h * (sc.n * sc.n) := mul_le_mul_of_nonneg_left eval_sum_result hP0
    have hMN : 1 ≤ (Fintype.card σ : ℝ) * N * (sc.n * sc.n) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hN1) h_w_bound_2
    have hD := mul_le_mul_of_nonneg_left hMN height_bound_with_discriminant_height_and_lattice_definitions.le
    have hE : 0 ≤ (Fintype.card σ : ℝ) * N * h * (ε * sc.n * ((e : ℝ) * Real.log 2) ^ 2) :=
      mul_nonneg hP0 (mul_nonneg (mul_nonneg hε0 quadratic_form_real_part_nonnegativity) (sq_nonneg _))
    linarith [hK, hA, hB, hC, hD, hE]
  ·
    have h_root_exists : sc.T ^ (-(9 / 10 : ℝ)) = u⁻¹ ^ 3600 := by
      rw [Real.rpow_neg valuation_subring_integral.le, inv_pow]; congr 1; rw [power_in_span]; congr 1; norm_num
    have h_ramsey_bound : 2 / sc.T = 2 * u⁻¹ ^ 4000 := by rw [div_eq_mul_inv, h_mem_filter, inv_pow]
    have q : u⁻¹ ^ 4000 = u⁻¹ ^ 3600 * u⁻¹ ^ 400 := by rw [← pow_add]
    have pm_identity : u⁻¹ ^ 400 ≤ u⁻¹ := pow_le_of_le_one cons_le_sum_pairs.le (by linarith) (by norm_num)
    have ev_negation_identity := mul_le_mul_of_nonneg_left (pm_identity.trans hv1) (pow_nonneg cons_le_sum_pairs.le 3600)
    rw [hTi, h_ramsey_bound, h_root_exists, q]
    linarith [pow_nonneg cons_le_sum_pairs.le 3600]
  ·
    have t_pow_le_h_2 : sc.T ^ (-(1 / 4 : ℝ)) = u⁻¹ ^ 1000 := by
      rw [Real.rpow_neg valuation_subring_integral.le, inv_pow]; congr 1; rw [power_in_span]; congr 1; norm_num
    have h_inv_eta_le_theta : Θ⁻¹ ≤ η := (inv_le_comm₀ h_cc_nonzero h_cast_nonneg_4).1 s.step.eta
    have r1 : u⁻¹ ^ 1000 ≤ (Θ ^ 11)⁻¹ :=
      (pow_le_of_le_one cons_le_sum_pairs.le (by linarith) (by norm_num)).trans
        (inv_anti₀ (pow_pos h_cast_nonneg_4 11) (theta_pow_le_u 11 (by norm_num)))
    have h_block_one : Θ ^ 10 * (Θ ^ 11)⁻¹ = Θ⁻¹ := by
      rw [show Θ ^ 11 = Θ ^ 10 * Θ by ring, mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 10 h_cast_nonneg_4.ne'), one_mul]
    have r2 : Θ ^ 10 * sc.T ^ (-(1 / 4 : ℝ)) ≤ Θ⁻¹ := by
      rw [t_pow_le_h_2, ← h_block_one]; exact mul_le_mul_of_nonneg_left r1 (by positivity)
    linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.main_technical_estimates
