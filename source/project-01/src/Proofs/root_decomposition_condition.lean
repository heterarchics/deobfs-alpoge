import Proofs.sieve_bilinear_implication_chain

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField number_field_data

namespace extended_object_property

private theorem pow_one_twentieth_mul {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast left_kernel_of_one_minus_eps]
  congr 1
  ring

private theorem exists_20th_root_decomposition {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧
      J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg left_kernel_of_one_minus_eps _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [pow_one_twentieth_mul left_kernel_of_one_minus_eps] <;> norm_num

end extended_object_property

set_option maxHeartbeats 400000 in
theorem main_condition_m_holds : condition_m_proposition := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨main_result_with_hypotheses_padic_matrix_lie_algebra, hlt, -, ⟨dioph_component, -, h_padic_lie_result⟩, exists_homogeneous_representative, h_cardinality_bound_2, h_sieve_inequality, pred_trace, hcard, quadratic_fourier_bound, -, hnt⟩ := pb hP
  obtain ⟨h_q_ge_100, quadratic_form_real_part_nonnegativity, n_lt_q, h_vol_lower_bound, hUt⟩ := hP.par.q_lower_bound
  obtain ⟨hc₀, h_above_cond, h_root_subfield, is_homogeneous_5, hκ, -, h_sum_le_height, hη⟩ := hP.above.eq
  obtain ⟨-, -, -, h_sq_bound_2⟩ := hP.par.size
  have h_j_ge_twenty : (20 : ℝ) ≤ J := hP.sigma_tendsto_at_top.U36_one_plus_U_bound
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, cons_le_sum_pairs, h_index_set_def, eval_sum_result, h5, h_iterate_product_bound_2, root_decomposition_last⟩ := extended_object_property.exists_20th_root_decomposition j_squared_eq_neg_one
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast h_q_ge_100
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ Q := by linarith
  have zero_character_bounded_denominator : (0 : ℝ) < Q := by linarith
  have q_le_u : (Q : ℝ) ^ 100 ≤ U := by
    have h_pow_le_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans dioph_component
    exact_mod_cast h_pow_le_2
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num)).trans q_le_u)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have flat_subproperty_from_valuation_separation : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have height_of_finite_family_nonneg : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ integral_valued_implies_bounded_denominator hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) q_le_u 3
      _ ≤ t := hut 3 (by norm_num)
  rw [eval_sum_result] at hlt
  have h_lam_nonneg : (0 : ℝ) ≤ S.lam := S.lam.2
  have sigmoid_lt_one_x : (1 : ℝ) ≤ S.lam := (one_le_pow₀ flat_subproperty_from_valuation_separation).trans main_result_with_hypotheses_padic_matrix_lie_algebra
  have h_pow_bound_7 : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ flat_subproperty_from_valuation_separation hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have lam_le_v_sq : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right h_lam_nonneg (one_le_pow₀ flat_subproperty_from_valuation_separation)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := h_pow_bound_7 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ height_of_finite_family_nonneg cons_le_sum_pairs (by norm_num)).1 h2
  have hv1 : 1 ≤ v := flat_subproperty_from_valuation_separation.trans htv
  have h_mul_self_sqrt : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have t_le_v_sq : t ≤ v ^ 2 := by simpa using h_pow_bound_7 1 (by norm_num)
  have h_v_sq_le_j : v ^ 2 ≤ J := h_index_set_def ▸ h_mul_self_sqrt (by norm_num)
  have htJ : t ≤ J := t_le_v_sq.trans h_v_sq_le_j
  have hb_result_2 : (S.lam : ℝ) ≤ J := lam_le_v_sq.trans h_v_sq_le_j
  have h_extra_60 : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have h_delta_bound_7 : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have h_pow_bound_9 : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) sigmoid_lt_one_x
  have h_rho_3 : ((derived_object S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have h_rho_pos : 1 ≤ (derived_object S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos h_pow_bound_9)
  have h_ceil_bound_4 : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((derived_object S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((derived_object S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by norm_num)) h_lam_nonneg
      _ ≤ v ^ 2 := hlt
  have sym_implies : (Ω.r : ℝ) ≤ U := by exact_mod_cast h_padic_lie_result
  obtain ⟨-, -, -, -, -, -, -, hf_component, -⟩ := hf (0 : 𝓞 A.F) 0
  have threshold_nonneg_2 : 0 ≤ threshold_H A.F n := by unfold threshold_H; positivity
  have h_log_bound_30 : 0 ≤ log_three_times_bound_plus_house A.F := hP.par.size.2.1
  have h_q_deg_bound : (Q : ℝ) * degree_dependent_constant A.F ≤ J :=
    calc (Q : ℝ) * degree_dependent_constant A.F ≤ (Q : ℝ) ^ 100 * degree_dependent_constant A.F := by
          gcongr; exact le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num)
      _ ≤ (Q : ℝ) ^ 100 * (log_three_times_bound_plus_house A.F + degree_dependent_constant A.F + threshold_H A.F n) := by
          gcongr; linarith
      _ ≤ J := h_sq_bound_2
  have degree_le_jq : degree_dependent_constant A.F ≤ J / Q := by
    rw [le_div_iff₀ zero_character_bounded_denominator, mul_comm]; exact h_q_deg_bound
  refine
    { q_lower_bound := h_q_ge_100
      n_positive := quadratic_form_real_part_nonnegativity
      pair_n_le_m_plus_one := n_lt_q
      U36_one_plus_U_bound := h_extra_60 60 (by norm_num)
      group_order_times_T_power_bound := ?_
      sum_lo_sq_times := ?_
      tr := ?_
      entropy_bound_m := ?_
      low := ?_
      sieve_constant := ?_
      lemma_nat_inequality := ?_
      normalized_squared_norm := ?_
      root_in_subfield := ?_
      shift_join := ?_
      nodes := ?_
      card_is_finite := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)).trans main_result_with_hypotheses_padic_matrix_lie_algebra)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, is_homogeneous_5]
    obtain ⟨nat_index_eq, pair_two_eq_add, -, pair_four_eq_neg⟩ := hP.num.sum_lo_sq_times
    exact ⟨nat_index_eq.trans pair_two_eq_add, pair_four_eq_neg⟩
  ·
    change S.sqrt_eight_lambda_eta ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨pred_trace.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((h_extra_60 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.entropy_bound_m ≤ J / (Q : ℝ) ^ 60
    rw [h_iterate_product_bound_2] at exists_homogeneous_representative
    rw [le_div_iff₀ (by positivity)]
    have z_sub_x_ne_zero : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.entropy_bound_m * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul exists_homogeneous_representative z_sub_x_ne_zero (by positivity) (by positivity)
      _ = J := by rw [h_index_set_def]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.quadratic_fourier_condition ∧
      (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.data_structure_height_bounds_and_theta_series_approximation ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [eval_sum_result]
    have h_pow_le_val : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans t_le_v_sq
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul h_pow_le_val hρ h_delta_bound_7 (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.quadratic_fourier_condition := h4.trans (h5 ▸ quadratic_fourier_bound)
      exact_mod_cast this
    · rw [h_sum_le_height, hP.num.data_structure_height_bounds_and_theta_series_approximation]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact h_index_set_def ▸ h_mul_self_sqrt (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [is_homogeneous_5]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ lam_le_v_sq)
  ·
    change 0 ≤ S.sieve_constant ∧ (Q : ℝ) ^ 20 * S.sieve_constant ≤ J ^ 6 ∧
      (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [eval_sum_result, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := h_extra_60 21 (by norm_num)
    have h_pow_le_pow_11 : (Q : ℝ) ^ 20 ≤ v ^ 2 :=
      (hqt 20 (by norm_num)).trans t_le_v_sq
    refine ⟨h_cardinality_bound_2, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.sieve_constant ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have conjecture_main_2 : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [conjecture_main_2]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [h_index_set_def, ← pow_mul]; exact h_mul_self_sqrt (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact h_extra_60 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧
      (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.linear_poly_t - t ^ 2) ≤ Real.exp (-10 * t)
    rw [h_root_subfield, hP.num.linear_poly_t]
    refine ⟨Real.exp_pos _, ?_⟩
    have monic_root_height_bound : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have radius_bound_3 : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r :=
            pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have q_pow_bound : (Q : ℝ) ^ 80 ≤ Real.exp t :=
      (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have h_linear_map : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) height_of_finite_family_nonneg
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.linear_poly_t ∧ t ^ 2 + S.linear_poly_t ≤ J / (Q : ℝ) ^ 60 ∧
      J / (Q : ℝ) ^ 12 + 3 * t ^ 2 + 2 * 0 * (Ω.r : ℝ) ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ (0 : ℝ) ≤ 0
    rw [h_root_subfield, hP.num.linear_poly_t]
    refine ⟨one_le_pow₀ flat_subproperty_from_valuation_separation, by linarith, ?_, by simp, ?_, le_rfl⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ flat_subproperty_from_valuation_separation two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (h_pow_bound_7 3 (by norm_num)).trans h_v_sq_le_j
    · have v_le_bound_expr : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (h_pow_bound_7 3 (by norm_num)).trans h_v_sq_le_j
      linarith
  ·
    intro P h_meromorphic_entries
    obtain ⟨p1, p2⟩ := hP.num.shift_join P.1 (hP.above.mem P h_meromorphic_entries)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ h_lam_nonneg hb_result_2 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (derived_object S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧
      ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      error_term_bound_sieve_bilinear_intersection_axioms S.c₀ (Q ^ 122) (Q ^ 45 * (derived_object S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [eval_sum_result, root_decomposition_last]
    have h_prod_le_j : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans h_v_sq_le_j
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, h_prod_le_j⟩
    · apply Nat.le_floor
      push_cast
      exact h_ceil_bound_4
    · push_cast
      have h_pow_le_3 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [h_index_set_def]; ring
    · rw [h_above_cond]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := h_extra_60 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold error_term_bound_sieve_bilinear_intersection_axioms
      push_cast
      have h_log_height_nonneg_4 : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((derived_object S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((derived_object S V U J t).ρ : ℝ)) = X at h_log_height_nonneg_4 h_ceil_bound_4 ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) :=
            mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [h_index_set_def]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := h_mul_self_sqrt (by norm_num)
        _ = J ^ 2 := by rw [← h_index_set_def]; ring
  ·
    change Q ^ 45 * (derived_object S V U J t).ρ ≤ Q ^ 45 * (derived_object S V U J t).ρ ∧
      1 ≤ (derived_object S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (derived_object S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, h_rho_pos, ?_, ?_⟩
    · rw [root_decomposition_last]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ flat_subproperty_from_valuation_separation (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [h_index_set_def]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := h_mul_self_sqrt (by norm_num)
    · push_cast
      have h_six_q_pow_pos : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((derived_object S V U J t).ρ : ℝ)) ≤
          (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have h_ineq_72 : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ flat_subproperty_from_valuation_separation (by norm_num)
            _ ≤ S.lam := main_result_with_hypotheses_padic_matrix_lie_algebra
        calc (Q : ℝ) ^ 45 * ((derived_object S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((derived_object S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change degree_dependent_constant A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, log_house (Ω.mon I) ≤ J / (Q : ℝ)
    refine ⟨degree_le_jq.trans (div_le_self j_squared_eq_neg_one integral_valued_implies_bounded_denominator), ?_, fun I => (Ω.le I).trans degree_le_jq⟩
    rw [le_div_iff₀ zero_character_bounded_denominator]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num)).trans q_le_u
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end bounded_height_framework_2.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_conditions
