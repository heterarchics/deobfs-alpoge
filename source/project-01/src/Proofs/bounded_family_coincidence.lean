import Proofs.bilinear_form_matrix
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)
open matrix_quadratic_form_bounds.number_theoretic_transfer.G

theorem exponential_dominates_linear_number_theoretic_transfer (A B : ℕ) : ∃ m, A * m + B ≤ 2 ^ m := by
  refine ⟨2 * (2 * A + B), ?_⟩
  have h : 2 * A + B + 1 ≤ 2 ^ (2 * A + B) := Nat.lt_two_pow_self
  rw [two_mul (2 * A + B), pow_add]
  nlinarith [Nat.mul_le_mul h h]

theorem bounded_family_coincidence {κ : Type} [Fintype κ] [DecidableEq κ] (J : ℕ) (v : ℕ → κ → κ → ℤ) (B E : ℝ) (hB : 1 ≤ B)
    (hE : 0 ≤ E) (ratio_le_sum_cross : ∀ j < J, ∀ a b, ‖v j a b‖ ≤ B)
    (left_kernel_of_one_minus_eps : (3 * B) ^ (Fintype.card κ * Fintype.card κ) * E ≤ J) :
    ∃ (w : κ → κ → ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w := by
  obtain ⟨w, -, hw⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to (s := Finset.range J) (f := v)
    (t := Fintype.piFinset fun _ : κ => Fintype.piFinset fun _ : κ => Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊) (b := E)
    (fun j hj => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by
      have h := ratio_le_sum_cross j (Finset.mem_range.1 hj) a b
      rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.le_floor, ← Int.natCast_floor_eq_floor (by linarith)] at h
      exact Finset.mem_Icc.2 (abs_le.1 h))
    ⟨0, Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun b => by simp⟩ (by
      have h1 : (Finset.Icc (-(⌊B⌋₊ : ℤ)) ⌊B⌋₊).card = 2 * ⌊B⌋₊ + 1 := by
        rw [Int.card_Icc]
        omega
      have h2 := Nat.floor_le (zero_le_one.trans hB)
      rw [Finset.card_range, nsmul_eq_mul]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hE) left_kernel_of_one_minus_eps
      rw [Fintype.card_piFinset]
      simp only [Fintype.card_piFinset, h1, Finset.prod_const, Finset.card_univ]
      push_cast
      rw [← pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _)
  exact ⟨w, _, hw, fun j hj => ⟨Finset.mem_range.1 (Finset.mem_filter.1 hj).1, (Finset.mem_filter.1 hj).2⟩⟩

theorem main_hypothesis_set_3_holds : main_hypothesis_set_3 := by
  intro counting_function_upper_bound_choice_cardinality_bounds lie_algebra_decomp main_implication_one_holds_number_theoretic_transfer aeval_valuation_one_preserved bounded_communicator_implication_group_action_estimates g c₀
  obtain ⟨C0, -, hE⟩ := aeval_valuation_one_preserved g
  obtain ⟨C, hC, hT⟩ := bounded_communicator_implication_group_action_estimates g
  obtain ⟨c1, h1⟩ := exists_nat_ceil_dominates_power (16 * C) 4
  set n := Fintype.card (fin_g_coproduct g × fin_g_coproduct g) * Fintype.card (fin_g_coproduct g × fin_g_coproduct g) with hn
  obtain ⟨m, hm⟩ := exponential_dominates_linear_number_theoretic_transfer (c₀ * n) ((c1 + c₀ + 1) * n + 7)
  obtain ⟨p, hp⟩ : ∃ p, p = c1 + (m + 1) * c₀ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (p + 1) * n + 1 := ⟨_, rfl⟩
  have h_sum_le_height : (D + 6 : ℝ) ≤ 2 ^ m := by
    have : D + 6 ≤ 2 ^ m := le_trans (le_of_eq (by rw [hD, hp]; ring)) hm
    exact_mod_cast this
  obtain ⟨c2, h2⟩ := exists_nat_ceil_dominates_power p 1
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := exists_nat_ceil_dominates_power ((D + 6) ^ c₀) c₀
  refine ⟨c2 + matrix_divisibility_implies_subspace_preservation, fun G _ ρ 𝒯 A a τ₀ Y Z hG hτ map_eq_target => ?_⟩
  obtain ⟨box_power, box_scalar_multiple, card_le_two_pow_threshold, complex_expression_le_bound, bound_le_two_pow_threshold⟩ := hG.base
  have hY := hG.two
  have hR := box_power.1
  have jac_det_field : 1 ≤ Z := by linarith
  set E := Real.exp Z with h_k_exists_2
  have h_pow_le_e : Z + 1 ≤ E := Real.add_one_le_exp Z
  have fourier_parity : 1 ≤ E := by linarith
  have hYE : Real.exp Y ≤ E := Real.exp_le_exp.2 map_eq_target
  have h_r_bound_le_qy : 1 ≤ Real.exp Y := Real.one_le_exp (by linarith)
  set q := ⌈18 * E⌉₊ with hq
  set J := ⌈E ^ D⌉₊ with left_kernel_of_one_minus_eps
  have field_extension_valuation_closure : 18 * E ≤ q := Nat.le_ceil _
  have galois_sum_bound : E ^ D ≤ J := Nat.le_ceil _
  have q0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  have eisenstein_lambert_series : 0 < J := Nat.ceil_pos.2 (by positivity)
  have h_log_height_nonneg_2 : (0 : ℝ) < (q * J : ℕ) := by exact_mod_cast mul_pos q0 eisenstein_lambert_series
  have hQ : Real.log (q * J : ℕ) ≤ (D + 5) * Z := by
    have existence_of_t_and_pi : (q : ℝ) ≤ E ^ 4 := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ 18 * E by positivity)).le
      have h4 : (3 : ℝ) ^ 3 ≤ E ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      rw [pow_succ]
      nlinarith
    have s_unit_equation_bound : (J : ℝ) ≤ E ^ (D + 1) := by
      have := (Nat.ceil_lt_add_one (show 0 ≤ E ^ D by positivity)).le
      have h4 : 1 ≤ E ^ D := one_le_pow₀ fourier_parity
      rw [pow_succ]
      nlinarith
    rw [Real.log_le_iff_le_exp h_log_height_nonneg_2, show (D + 5 : ℝ) = (4 + (D + 1) : ℕ) by push_cast; ring, Real.exp_nat_mul,
      pow_add, Nat.cast_mul]
    exact mul_le_mul existence_of_t_and_pi s_unit_equation_bound (Nat.cast_nonneg _) (by positivity)
  have ht : ∀ j < J, (j : ℝ) / (q * J : ℕ) ≤ a.R / 18 := fun j hj => by
    have h4 : 1 ≤ a.R * E := by
      have : Real.exp (-Y) * Real.exp Y = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact this.ge.trans (mul_le_mul card_le_two_pow_threshold hYE (by linarith) hR.le)
    have h5 : (j : ℝ) ≤ J := by exact_mod_cast hj.le
    rw [div_le_iff₀ h_log_height_nonneg_2, Nat.cast_mul, ← mul_assoc]
    refine h5.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) ?_)
    nlinarith
  have hnm : ∀ j : ℕ, ‖(j : ℂ) / (q * J : ℕ) - a.c‖ = (j : ℝ) / (q * J : ℕ) := fun j => by
    rw [box_scalar_multiple, sub_zero, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have key : ∀ j : ℕ, ∃ v : indexed_function g ℤ, j < J → bounded_by_m (E ^ p) v ∧ ∃ τ ∈ 𝒯, τ false = sym (a.β (j / (q * J : ℕ))) ∧
      ∃ 𝔥 N, lie_ideal_commutator_condition 𝔥 (τ false) ∧ projection_structure_step_filtration_projection 𝔥 N v ∧ (N : ℝ) ≤ Z ^ (c2 + matrix_divisibility_implies_subspace_preservation) := fun j => by
    by_cases hj : j < J
    swap
    · exact ⟨0, fun h => absurd h hj⟩
    have t1 := ht j hj
    have t0 : 0 ≤ (j : ℝ) / (q * J : ℕ) := by positivity
    obtain ⟨τ, hτ1, hτ2, 𝔥, N, a1, a2, a3⟩ := hG.monoid_inequality_bound j (q * J) (mul_pos q0 eisenstein_lambert_series)
      (hj.le.trans (Nat.le_mul_of_pos_left J q0)) (by linarith)
    have hN := ((lie_algebra_decomp g _).2.1 𝔥 a1.1).1
    obtain ⟨v, ratio_le_sum_cross⟩ := ((counting_function_upper_bound_choice_cardinality_bounds g 𝔥 _ hN).2.2.2.1 N).1 a2
    have a_le_t_minus_invR_times_J_with_Q : (N : ℝ) ≤ ((D + 6) * Z) ^ c₀ := a3.trans (pow_le_pow_left₀
      (add_nonneg (by linarith) (Real.log_natCast_nonneg _)) (by linarith) _)
    have e1 := main_implication_one_holds_number_theoretic_transfer g a box_power (j / (q * J : ℕ)) (by rw [mem_ball, dist_eq_norm, hnm]; linarith)
    rw [hnm, ← hτ2, box_scalar_multiple, ← bound_le_two_pow_threshold] at e1
    have e2 := ((hE _ (hG.fg_implies_finite_span.mem _ complex_expression_le_bound false)).2.2.2 _ a1.1.1).2
    have phi_preserves_sum_condition := (e2 2 one_le_two ((e2 _ (by
      rw [le_div_iff₀ (by linarith)]
      linarith) e1).2.1 2 (by
      rw [div_le_iff₀ (by linarith)]
      linarith))).2.2.2.2.1 _ hτ
    refine ⟨v, fun _ => ⟨bound_mono_real ((hT 𝔥 _ N v hN ratio_le_sum_cross).2.2.1 _ (by linarith) phi_preserves_sum_condition) ?_, τ, hτ1, hτ2, 𝔥, N, a1, ratio_le_sum_cross, ?_⟩⟩
    · have iterated_double_bound_ackermann_five : (N : ℝ) ≤ (E ^ (m + 1)) ^ c₀ := a_le_t_minus_invR_times_J_with_Q.trans (pow_le_pow_left₀ (by positivity) (by
        rw [pow_succ]
        exact mul_le_mul (h_sum_le_height.trans (pow_le_pow_left₀ zero_le_two (by linarith) m)) (by linarith) (by linarith)
          (by positivity)) _)
      calc C * N * (2 * Real.exp Y) ^ 4 ≤ C * N * (2 * E) ^ 4 := by gcongr
        _ = 16 * C * E ^ 4 * N := by ring
        _ ≤ E ^ c1 * (E ^ (m + 1)) ^ c₀ := mul_le_mul (h1 E (by linarith)) iterated_double_bound_ackermann_five (Nat.cast_nonneg _) (by positivity)
        _ = _ := by rw [hp, pow_add E c1, pow_mul]
    · rw [mul_pow] at a_le_t_minus_invR_times_J_with_Q
      exact (a_le_t_minus_invR_times_J_with_Q.trans (h3 Z (by linarith))).trans (pow_le_pow_right₀ jac_det_field (by omega))
  choose v ratio_le_sum_cross using key
  obtain ⟨w, P, p1, p2⟩ : ∃ (w : indexed_function g ℤ) (P : Finset ℕ), E ≤ P.card ∧ ∀ j ∈ P, j < J ∧ v j = w :=
    bounded_family_coincidence J v (E ^ p) E (one_le_pow₀ fourier_parity) (by linarith) (fun j hj => (ratio_le_sum_cross j hj).1) (by
    refine le_trans ?_ galois_sum_bound
    rw [hD, pow_succ, pow_mul E, pow_succ' E p, ← hn]
    gcongr
    linarith)
  obtain ⟨ring_int_embedding, hj0⟩ : P.Nonempty := Finset.card_pos.1 (by exact_mod_cast (show (0 : ℝ) < P.card by linarith))
  refine ⟨w, P.map ⟨fun j : ℕ => (j : ℂ) / (q * J : ℕ), fun i j h => ?_⟩, by rwa [Finset.card_map], ?_, fun t h => ?_⟩
  · exact_mod_cast (div_left_inj' (Nat.cast_ne_zero.2 (mul_pos q0 eisenstein_lambert_series).ne')).1 h
  · refine bound_mono_real ((p2 ring_int_embedding hj0).2 ▸ (ratio_le_sum_cross ring_int_embedding (p2 ring_int_embedding hj0).1).1) ?_
    rw [h_k_exists_2, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := h2 Z (by linarith)
    rw [pow_one] at this
    exact this.trans (pow_le_pow_right₀ jac_det_field (by omega))
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 h
    refine ⟨?_, (p2 j hj).2 ▸ (ratio_le_sum_cross j (p2 j hj).1).2⟩
    rw [mem_closedBall, dist_eq_norm]
    exact (hnm j).trans_le (ht j (p2 j hj).1)

end matrix_quadratic_form_bounds.number_theoretic_transfer
