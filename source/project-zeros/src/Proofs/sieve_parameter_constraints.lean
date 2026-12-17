module
public import Proofs.parameter_constraints_setup
public import Proofs.sieve_constant_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.sieve_bootstrap_existence spectral_character_approximation.subexponential_matrix

def threshold_constant (supported_by_K_only nat_matrix_to_real cS : ℕ) (c₁ : ℝ) : ℕ := 10 ^ 6 * (supported_by_K_only + nat_matrix_to_real + cS + ⌈c₁⌉₊ + 1)

structure parameter_constraints_sieve_complexity_parameter_bounds (supported_by_K_only c : ℕ) (Θ : ℝ) (sc : sieve_parameter_context) (h η : ℝ) (m : ℕ) (M : ℝ) (e e' : ℕ → ℕ) (G : ℕ)
    (N len : ℝ) : Prop where
  hundred_le_Theta : 10 ^ 9 ≤ Θ
  sc_T_lower_bound : 10 ^ 5000 ≤ sc.T
  theta_power_le_threshold : ∀ n ≤ c, Θ ^ n ≤ sc.T
  log_bound_4 : (c : ℝ) * Real.log sc.T ≤ 3 * Θ
  T_pow : ∀ n ≤ c, sc.T ^ n ≤ h
  h_eta_pos_4 : 0 < η
  eta_bound_7 : η ≤ Θ ^ (-(c : ℝ))
  o_one_bound : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243))
  m_lower_bound_3 : 2 ≤ M
  size_le_t_pow : M * (4 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ)
  polynomial_inequality_bound_bounded_growth_height_transcendence : (m : ℝ) ^ 2 ≤ Θ
  lattice_norm_exp_bound : N ≤ 2 * Θ
  approximation_bound_nonneg : 0 ≤ len
  support_exponent_le_of_norm_le_pow : len ≤ N
  e_zero_ge_one : 1 ≤ e 0
  equiv_downward_closing : ∀ s ≤ m, e 0 ≤ e s ∧ e s ≤ e' s
  threshold_bound_6 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ
  cur_k_pow_60_le_T : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 20 ≤ (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ)
  tail_span_le_full_span : (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 20)
  U36_one_plus_U_bound : Θ ^ ((c : ℝ) / 2) ≤ capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ)
  j_filtration_decreasing : capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) ≤ sc.T
  weight_nonneg_x : 0 ≤ sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ))
  sqrt_log_ratio_bound : sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ)) ≤ Θ ^ (-((c : ℝ) / 10))
  t_eq : (ratio_scale_factor supported_by_K_only h Θ : ℝ) = linear_scale_factor h Θ / ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ
  t_lower_bound : h / Θ ^ (4 * supported_by_K_only + 10) ≤ (ratio_scale_factor supported_by_K_only h Θ : ℝ)
  neighborhood_ordering_transitivity : (ratio_scale_factor supported_by_K_only h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * supported_by_K_only + 10)

theorem parameter_constraints_from_hypothesis (supported_by_K_only c : ℕ) (hc : 10 ^ 6 * (supported_by_K_only + 1) ≤ c) {Θ : ℝ} {w : main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : base_parameter_constraints (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s)) :
    parameter_constraints_sieve_complexity_parameter_bounds supported_by_K_only c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length := by
  classical
  have env := H.env
  have hΘ : (10 : ℝ) ^ 9 ≤ Θ := H.hundred_le_Theta
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := le_trans (one_le_pow₀ (by norm_num)) hΘ
  have h_cast_nonneg_4 : (0 : ℝ) < Θ := lt_of_lt_of_le one_pos h_defect_lower_bound
  have h_theta_lower : (20 : ℝ) ≤ Θ := le_trans (by norm_num) hΘ
  have field_descent_to_polynomial : (10 : ℝ) ^ 5000 ≤ sc.T := env.main_hypothesis_implies_conclusion_main_hypothesis_bundle.1
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) field_descent_to_polynomial
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have h_log_abs_norm : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_third_3 : Θ ^ c ≤ sc.T := env.theta_power_bound_5
  have h_continuous_3 : sc.T ^ c ≤ h := env.t_upper_bound
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h := le_trans (pow_nonneg valuation_subring_integral.le _) h_continuous_3
  have hPc : Θ ^ (c : ℝ) ≤ sc.T := by rw [Real.rpow_natCast]; exact h_third_3
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have supported_by_k_3 : ((4 * supported_by_K_only + 21 : ℕ) : ℝ) ≤ (c : ℝ) / 2 := by
    have h1 : ((10 ^ 6 * (supported_by_K_only + 1) : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    have h2 : (0 : ℝ) ≤ supported_by_K_only := Nat.cast_nonneg supported_by_K_only
    push_cast at h1 ⊢
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he0 : 1 ≤ e 0 := by
    have hf := H.floor
    have h5 : 0 < Real.log 5 := Real.log_pos (by norm_num)
    have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_max_lt_chain : 0 < ((m : ℝ) + 1) * Real.log 5 := mul_pos (by positivity) h5
    have h_case : 0 ≤ (c : ℝ) * Real.log sc.T := mul_nonneg hc0 h_log_abs_norm
    rcases Nat.eq_zero_or_pos (e 0) with h0 | h0
    · rw [h0] at hf
      push_cast at hf
      linarith
    · exact h0
  have he'0 : (1 : ℝ) ≤ e' 0 := by rw [H.e_zero_is_one]; exact_mod_cast he0
  have exponential_inverse_for_level_two : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_m_sq_bound_3 : (m : ℝ) ^ 2 ≤ Θ :=
    le_trans (le_mul_of_one_le_right (by positivity) he'0) (H.threshold_bound_6 0 (Nat.zero_le _))
  have h_log_bound_86 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ := fun s hs =>
    le_trans (le_mul_of_one_le_left (Nat.cast_nonneg _) exponential_inverse_for_level_two) (H.threshold_bound_6 s hs)
  have hmono : ∀ s ≤ m, e 0 ≤ e s := by
    intro s hs
    induction s with
    | zero => exact le_rfl
    | succ k ih =>
      have hg := H.distance_p1X_2L k (by omega)
      exact le_trans (ih (by omega)) (by omega)
  have hS : (L.sum : ℝ) ≤ (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) := by
    have h1 : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), e' s :=
      hN.trans (Nat.mul_le_mul_left _ (Finset.sum_le_sum fun s _ => Nat.sub_le _ _))
    exact_mod_cast h1
  have hsum : (m : ℝ) * ((m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ)) ≤ ((m : ℝ) + 1) * Θ := by
    rw [← mul_assoc, Finset.mul_sum]
    calc ∑ s ∈ Finset.range (m + 1), (m : ℝ) * m * e' s
        ≤ ∑ _s ∈ Finset.range (m + 1), Θ := Finset.sum_le_sum fun s hs => by
          have h1 := H.threshold_bound_6 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
          nlinarith
      _ = ((m : ℝ) + 1) * Θ := by simp
  have hX : (m : ℝ) * ∑ s ∈ Finset.range (m + 1), (e' s : ℝ) ≤ 2 * Θ := by
    refine le_of_mul_le_mul_left (hsum.trans ?_) (by linarith : (0 : ℝ) < m)
    nlinarith [mul_nonneg (sub_nonneg.2 hm1) h_cast_nonneg_4.le]
  have one_le_lambda : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * ((m : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_log_t_ge_three : (c : ℝ) * Real.log sc.T ≤ 3 * Θ := by
    have h1 := H.lower_endpoint_bound
    have h2 := H.lo_le
    have h3 : 0 ≤ (sc.n : ℝ) * Real.log sc.Y :=
      mul_nonneg (Nat.cast_nonneg _) (le_trans zero_le_one sc.log_Y_at_least_one)
    linarith
  have ho₁ : o₁ sc ≤ Θ ^ (-((c : ℝ) / 243)) := by
    have e1 : o₁ sc = sc.T ^ (-(1 / 243 : ℝ)) := by
      unfold o₁ zmod_equidistribution_main.sieve_decay_power; norm_num
    have e2 : Θ ^ (-((c : ℝ) / 243)) = (Θ ^ (c : ℝ)) ^ (-(1 / 243 : ℝ)) := by
      rw [← Real.rpow_mul h_cast_nonneg_4.le]; congr 1; ring
    rw [e1, e2]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hPc (by norm_num)
  have hxe : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 20 = Θ ^ (4 * supported_by_K_only + 20) := by rw [← pow_mul, ← pow_add]
  have hx1 : (1 : ℝ) ≤ (Θ ^ 4) ^ supported_by_K_only * Θ ^ 20 := by rw [hxe]; exact one_le_pow₀ h_defect_lower_bound
  have h_lower_bound_44 : (Θ ^ 4) ^ supported_by_K_only * Θ ^ 20 ≤ (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) := by unfold ceiling_power_bound_gap_condition_sieve_construction; exact Nat.le_ceil _
  have hkle : (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ 2 * ((Θ ^ 4) ^ supported_by_K_only * Θ ^ 20) := by
    unfold ceiling_power_bound_gap_condition_sieve_construction; exact (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have transition_matrix_existence : (0 : ℝ) < ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ := lt_of_lt_of_le one_pos (hx1.trans h_lower_bound_44)
  have hA2 : Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) = Θ ^ (c : ℝ) := by
    rw [← Real.rpow_add h_cast_nonneg_4]; congr 1; ring
  have integral_sq_bound : 2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ Θ ^ ((c : ℝ) / 2) := by
    calc 2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ 4 * Θ ^ (4 * supported_by_K_only + 20) := by rw [← hxe]; linarith
      _ ≤ Θ * Θ ^ (4 * supported_by_K_only + 20) := by gcongr; linarith
      _ = Θ ^ ((4 * supported_by_K_only + 21 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, show 4 * supported_by_K_only + 21 = (4 * supported_by_K_only      + 20) + 1 by ring, pow_succ]; ring
      _ ≤ Θ ^ ((c : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le          h_defect_lower_bound supported_by_k_3
  have left_kernel_of_one_minus_eps : Θ ^ ((c : ℝ) / 2) ≤ capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) := by
    unfold capped_dyadic_ratio
    refine le_min ?_ ?_
    · rw [le_div_iff₀ (by linarith)]
      calc Θ ^ ((c : ℝ) / 2) * (2 * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ)) ≤ Θ ^ ((c : ℝ) / 2) * Θ ^ ((c : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left integral_sq_bound (by positivity)
        _ = Θ ^ (c : ℝ) := hA2
        _ ≤ 2 ^ G := H.threshold_bound_5
    · exact (Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound (by linarith)).trans hPc
  have j_squared_eq_neg_one : 0 < capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) := lt_of_lt_of_le (by positivity) left_kernel_of_one_minus_eps
  have hϖ : sqrt_log_ratio (capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ)) ≤ Θ ^ (-((c : ℝ) / 10)) := by
    generalize capped_dyadic_ratio sc G (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ) = J at left_kernel_of_one_minus_eps j_squared_eq_neg_one ⊢
    unfold sqrt_log_ratio
    have hs : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt j_squared_eq_neg_one.le
    have hs0 : 0 ≤ Real.sqrt J := Real.sqrt_nonneg J
    have nonvanishing_log_representation : Real.log J ≤ 2 * Real.sqrt J := by
      have h1 := Real.log_le_rpow_div j_squared_eq_neg_one.le (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h1
      linarith [show Real.sqrt J / (1 / 2) = 2 * Real.sqrt J by ring]
    have hsA : Θ ^ ((c : ℝ) / 4) ≤ Real.sqrt J := by
      have h1 := Real.sqrt_le_sqrt left_kernel_of_one_minus_eps
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h_cast_nonneg_4.le] at h1
      have bounded_rational_projection_from_linear_map : (c : ℝ) / 4 = (c : ℝ) / 2 * (1 / 2) := by ring
      rw [bounded_rational_projection_from_linear_map]; exact h1
    have hu0 : 0 ≤ Θ ^ (-((c : ℝ) / 10)) := by positivity
    have hu : (Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4) = Θ ^ ((c : ℝ) / 20) := by
      rw [sq, ← Real.rpow_add h_cast_nonneg_4, ← Real.rpow_add h_cast_nonneg_4]; congr 1; ring
    have h_pow_le_pow_48 : (20 : ℝ) ≤ Θ ^ ((c : ℝ) / 20) := by
      have h1 : (1 : ℝ) ≤ (c : ℝ) / 20 := by
        have := supported_by_k_3; push_cast at this; linarith
      calc (20 : ℝ) ≤ Θ := h_theta_lower
        _ = Θ ^ (1 : ℝ) := (Real.rpow_one Θ).symm
        _ ≤ Θ ^ ((c : ℝ) / 20) := Real.rpow_le_rpow_of_exponent_le h_defect_lower_bound h1
    have log_bound_8 : 10 * Real.log J ≤ (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by
      calc 10 * Real.log J ≤ 20 * Real.sqrt J := by linarith
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Θ ^ ((c : ℝ) / 4)) * Real.sqrt J := by
          rw [hu]; exact mul_le_mul_of_nonneg_right h_pow_le_pow_48 hs0
        _ ≤ ((Θ ^ (-((c : ℝ) / 10))) ^ 2 * Real.sqrt J) * Real.sqrt J := by gcongr
        _ = (Θ ^ (-((c : ℝ) / 10))) ^ 2 * J := by rw [mul_assoc, hs]
    rw [Real.sqrt_le_left hu0, div_le_iff₀ j_squared_eq_neg_one]
    exact log_bound_8
  have h_lam_nonneg : 0 ≤ linear_scale_factor h Θ := by unfold linear_scale_factor; positivity
  have ht : (ratio_scale_factor supported_by_K_only h Θ : ℝ) = linear_scale_factor h Θ / ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ := by
    show (((linear_scale_factor h Θ / ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ).toNNReal : ℝ≥0) : ℝ) = _
    exact Real.coe_toNNReal _ (div_nonneg h_lam_nonneg (Nat.cast_nonneg _))
  have hP : (0 : ℝ) < Θ ^ (4 * supported_by_K_only + 10) := by positivity
  have hsplit : Θ ^ (4 * supported_by_K_only + 20) = Θ ^ (4 * supported_by_K_only + 10) * Θ ^ 10 := by ring
  have h_upper_tail : h / Θ ^ (4 * supported_by_K_only + 10) ≤ (ratio_scale_factor supported_by_K_only h Θ : ℝ) := by
    rw [ht, div_le_div_iff₀ hP transition_matrix_existence]
    unfold linear_scale_factor
    calc h * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) ≤ h * (2 * Θ ^ (4 * supported_by_K_only + 20)) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left hkle height_bound_with_discriminant_height_and_lattice_definitions
      _ = 2 * h * Θ ^ 10 * Θ ^ (4 * supported_by_K_only + 10) := by rw [hsplit]; ring
  have h_div_le_self_3 : (ratio_scale_factor supported_by_K_only h Θ : ℝ) ≤ 2 * h / Θ ^ (4 * supported_by_K_only + 10) := by
    rw [ht, div_le_div_iff₀ transition_matrix_existence hP]
    unfold linear_scale_factor
    calc 2 * h * Θ ^ 10 * Θ ^ (4 * supported_by_K_only + 10) = 2 * h * Θ ^ (4 * supported_by_K_only + 20) := by rw [hsplit]; ring
      _ ≤ 2 * h * (ceiling_power_bound_gap_condition_sieve_construction supported_by_K_only Θ : ℝ) := by
          rw [← hxe]; exact mul_le_mul_of_nonneg_left h_lower_bound_44 (by positivity)
  exact
    { hundred_le_Theta := hΘ
      sc_T_lower_bound := field_descent_to_polynomial
      theta_power_le_threshold := fun n hn => (pow_le_pow_right₀ h_defect_lower_bound hn).trans h_third_3
      log_bound_4 := h_log_t_ge_three
      T_pow := fun n hn => (pow_le_pow_right₀ analytic_approx hn).trans h_continuous_3
      h_eta_pos_4 := env.h_eta_pos_4
      eta_bound_7 := env.eta_bound_7
      o_one_bound := ho₁
      m_lower_bound_3 := by
        rw [hcard]
        nlinarith [mul_nonneg (sub_nonneg.2 one_le_lambda) (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      size_le_t_pow := by
        rw [hcard]
        have h1 := H.size_le_t_pow
        push_cast at h1
        linarith
      polynomial_inequality_bound_bounded_growth_height_transcendence := h_m_sq_bound_3
      lattice_norm_exp_bound := hS.trans hX
      approximation_bound_nonneg := Nat.cast_nonneg _
      support_exponent_le_of_norm_le_pow := by exact_mod_cast List.length_le_sum_of_one_le L fun i hi => (hL i hi).1
      e_zero_ge_one := he0
      equiv_downward_closing := fun s hs => ⟨hmono s hs, H.linear_log_cubic_bound s hs⟩
      threshold_bound_6 := h_log_bound_86
      cur_k_pow_60_le_T := h_lower_bound_44
      tail_span_le_full_span := hkle
      U36_one_plus_U_bound := left_kernel_of_one_minus_eps
      j_filtration_decreasing := by unfold capped_dyadic_ratio; exact min_le_right _ _
      weight_nonneg_x := by unfold sqrt_log_ratio; exact Real.sqrt_nonneg _
      sqrt_log_ratio_bound := hϖ
      t_eq := ht
      t_lower_bound := h_upper_tail
      neighborhood_ordering_transitivity := h_div_le_self_3 }

end spectral_character_approximation.subexponential_matrix.construction_threshold_bounds
