module

public import Proofs.separated_interval_card_bound
public import Proofs.asymptotic_log_power_bounds
public import Proofs.threshold_evaluation_bound
public import Proofs.affine_transform_sums

@[expose] public section

noncomputable section

namespace spectral_character_approximation
open additive_combinatorics_sieve additive_combinatorics_sieve.Field.field_galois_approximation Filter
variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

theorem field_extension_integral_element_property (hw : additive_combinatorics_sieve.Field.field_galois_approximation.unbounded_heights_exist L) (hh : additive_combinatorics_sieve.Field.field_galois_approximation.uniform_nonempty_property L) (hc : galois_sieve_bound_statement L)
    (hl : fiber_decomposition_bound_statement L) : group_action_approximation_property (additive_combinatorics_sieve.arith_frob_density L) := by
  classical
  intro β beta_ne_zero one_le_exp_beta
  obtain ⟨w₀, -⟩ := hw 0
  set β₁ : ℝ := min β (1 / 100) / 2 with h_beta_def
  have h_optimal_center_2 : 0 < min β (1 / 100) := lt_min beta_ne_zero (by norm_num)
  have h_beta1_pos : 0 < β₁ := by positivity
  have beta_le_one_hundredth : β₁ ≤ 1 / 100 := by have := min_le_right β (1 / 100); rw [h_beta_def]; linarith
  have beta_half_bound : β₁ ≤ β / 2 := by have := min_le_left β (1 / 100); rw [h_beta_def]; linarith
  obtain ⟨c₁, h_c1_exists, hc₁, hcol⟩ := hc w₀ β₁ h_beta1_pos beta_le_one_hundredth
  obtain ⟨K₀, h_k_zero, A, homogeneous_approx_4⟩ := prime_sum_bounded_measurable.main_asymptotic_bound_prime_sum_bounded_measurable L hl w₀ beta_ne_zero one_le_exp_beta
  set integral_valuation_lift : ℝ := max h_c1_exists 0 with integral_lift_def_eq
  set max_val_2 : ℝ := max h_k_zero 0 with max_def_2
  have h_divisibility_2 : 0 ≤ integral_valuation_lift := le_max_right _ _
  have nonneg_bound_2 : 0 ≤ max_val_2 := le_max_right _ _
  refine ⟨c₁ / 2, by positivity, integral_valuation_lift + 1, K₀, ?_⟩
  intro ε hε h_eps_quarter_pos δ hδ T_ge_ten_pow_eight
  obtain ⟨h₀, hh₀, hcol⟩ := hcol ε (δ / 2) hε (by positivity) (A + 2)
  obtain ⟨a', c₂, hcol⟩ := hcol (h₀ + 1)
  set false_paired_element_from_galois : ℝ := 3 * |a'| + h₀ + 8 with eq_def_paired_elem
  obtain ⟨c₃, homogeneous_approx_4⟩ := homogeneous_approx_4 false_paired_element_from_galois
  set c : ℕ := max c₂ c₃ + ⌈|A|⌉₊ + ⌈3 * |a'|⌉₊ + ⌈h₀⌉₊ + 45 with h_c_def_4
  obtain ⟨c', h_m_le_j⟩ := prime_sum_bounded_measurable.existence_of_witness_with_bounds L hh c
  obtain ⟨B, homogeneous_form_eval_diophantine_approximation_main_2⟩ := prime_sum_bounded_measurable.main_existence_bound_main_existence_growth_bound L w₀ c c' (by omega)
  obtain ⟨x₁, hcol⟩ := hcol B
  obtain ⟨x₂, homogeneous_approx_4⟩ := homogeneous_approx_4 B
  set d : ℝ := ((Fintype.card (L ≃ₐ[ℚ] L) : ℕ) : ℝ) with h_diff_def
  set lifted_derivation : ℝ := ((Fintype.card w₀.D : ℕ) : ℝ) with term_lbyirp
  have moller_character_formula : 0 ≤ d := Nat.cast_nonneg _
  have h_lifted_nonneg : 0 ≤ lifted_derivation := Nat.cast_nonneg _
  have hcR : (3 : ℝ) * |a'| + 45 ≤ c := by
    have h1 := Nat.le_ceil (3 * |a'|)
    have h2 : ⌈3 * |a'|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈3 * |a'|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have hermitian_matrix_eq : |A| + 3 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil |A|
    have h2 : ⌈|A|⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈|A|⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_double_le_succ : 45 ≤ c := by omega
  have h_c_lower_bound_2 : h₀ + 1 ≤ (c : ℝ) := by
    have h1 := Nat.le_ceil h₀
    have h2 : ⌈h₀⌉₊ + 45 ≤ c := by omega
    have h3 : ((⌈h₀⌉₊ : ℕ) : ℝ) + 45 ≤ (c : ℝ) := by exact_mod_cast h2
    linarith
  have h_binom_double_le : max c₂ c₃ ≤ c := by omega
  have e1 := prime_sum_bounded_measurable.log_over_ceil_pow_log_asymptotic_bounds hh₀ (show (0 : ℝ) < min (β₁ / 2) (1 / 50) by positivity)
  have e2 := prime_sum_bounded_measurable.asymptotic_polynomial_inequalities (d := d) (a' := a') (h₀ := h₀) (c := (c : ℝ)) beta_ne_zero moller_character_formula h_divisibility_2
    (by linarith [abs_nonneg a']) hh₀
  have eval_rename_sum_inr_eq_aeval_map := prime_sum_bounded_measurable.asymptotic_log_power_bounds (A := A) (ε := ε) (δ := δ) (integral_valuation_lift := integral_valuation_lift)
    (K := (1 + integral_valuation_lift) * (max_val_2 + d ^ 2)) (d := d) (c := (c : ℝ)) hε h_eps_quarter_pos hδ hermitian_matrix_eq
  have bounded_rational_projection_from_linear_map := prime_sum_bounded_measurable.asymptotic_exp_ceiling_bounds (B := B) (c := c) (c' := c') (d := lifted_derivation) (by omega) h_lifted_nonneg
  obtain ⟨x, ⟨⟨⟨⟨hsx, reduce_polynomial_identity_to_S⟩, h_factorization_6⟩, h_j_bound_2⟩, infimum_related_value⟩, h_upper_tail_2⟩ :=
    ((((homogeneous_form_eval_diophantine_approximation_main_2.and e1).and e2).and eval_rename_sum_inr_eq_aeval_map).and bounded_rational_projection_from_linear_map).and
      (eventually_ge_atTop (max (max x₁ x₂) (Real.exp T_ge_ten_pow_eight))) |>.exists
  obtain ⟨w, sc, h, entropy_uniform_bound, eval_nonzero, hex, h_sum_elim, norm_le_one_2, card_bound_11, h_set_eq_singleton, h_intro_var_17⟩ := hsx
  obtain ⟨hx1, h_poly_identity_2, poly_identity_third, reduced_identity, hK1, hKx⟩ := reduce_polynomial_identity_to_S
  obtain ⟨h_sum_bound_3, h_log_bound_156, h_unit_decomposition, h_ceil, hceil, h_log_nonneg_26⟩ := h_j_bound_2
  obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, h_q_exists_3, h_q0_lt_q⟩ := infimum_related_value
  have hx0 : 0 < x := by linarith
  have h_x1_le_x : x₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_upper_tail_2
  have h_x2_le_x : x₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_upper_tail_2
  have exp_val_le_x : Real.exp T_ge_ten_pow_eight ≤ x := le_trans (le_max_right _ _) h_upper_tail_2
  have log_nonneg_21 : 0 < Real.log x := Real.log_pos hx1
  set K : ℕ := ⌈x ^ h₀ * Real.log x⌉₊ with h_k_def_2
  set η : ℝ := prime_sum_bounded_measurable.truncated_scale h₀ x with eta_def_3
  have h_poly_bound_2 : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  have k_eta_bound_2 : (K : ℝ) * η = Real.log x := by
    rw [eta_def_3, prime_sum_bounded_measurable.truncated_scale, ← h_k_def_2]
    field_simp
  have h_cc_nonzero : 0 < η := by
    have : (0 : ℝ) < K := by exact_mod_cast hK1
    rw [eta_def_3, prime_sum_bounded_measurable.truncated_scale, ← h_k_def_2]
    positivity
  have h_eta_bound_4 : η ≤ β₁ / 2 := reduced_identity.trans (min_le_left _ _)
  have h_eta_le : η ≤ 1 / 50 := reduced_identity.trans (min_le_right _ _)
  obtain ⟨m, hm0, hm1, exponential_inverse_for_level_two⟩ := prime_sum_bounded_measurable.exists_power_of_two_between_prime_sum_bounded_measurable ⌈2 * x ^ (|a'| + 1)⌉₊
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fintype (GaloisField 2 m) := Fintype.ofFinite _
  have card_frame_bound : Fintype.card (GaloisField 2 m) = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m hm0]
  set NF : ℝ := ((2 ^ m : ℕ) : ℝ) with h_nf_def
  have h_power_bound_24 : 2 * x ^ (|a'| + 1) ≤ NF := (Nat.le_ceil _).trans (by rw [h_nf_def]; exact_mod_cast hm1)
  have h_nf_bound : NF ≤ 4 * x ^ (|a'| + 1) + 4 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ 2 * x ^ (|a'| + 1) by positivity)
    have h2 : NF ≤ 2 * (⌈2 * x ^ (|a'| + 1)⌉₊ : ℝ) + 2 := by
      rw [h_nf_def]
      exact_mod_cast exponential_inverse_for_level_two
    linarith
  obtain ⟨h_eval_eq_zero, approx_eigen_valuation, fiber_count_indexed, h_case, hsq⟩ := h_factorization_6 NF h_power_bound_24 h_nf_bound
  have height_bound_with_discriminant_height_and_lattice_definitions : 0 < h := by linarith
  let g : Parameters := ⟨h, η, K, height_bound_with_discriminant_height_and_lattice_definitions, h_cc_nonzero, h_eta_le⟩
  set q : ℕ := ⌈Real.exp (x ^ 2)⌉₊ with hq_def
  haveI : NeZero q := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let h_bounded_dependence : ℕ → Prop := fun n => x ^ ε ≤ n ∧ (n : ℝ) ≤ x ^ (0.9 : ℝ)
  let nR : ℕ → ℕ := fun n => if h_bounded_dependence n then n else ⌈x ^ ε⌉₊
  have hnR : ∀ n, h_bounded_dependence (nR n) := by
    intro n
    by_cases hn : h_bounded_dependence n
    · simp only [nR, if_pos hn]
      exact hn
    · simp only [nR, if_neg hn]
      exact ⟨Nat.le_ceil _, hceil⟩
  have hC := fun n => hcol x h_x1_le_x η h_poly_identity_2 poly_identity_third (nR n) (hnR n).1 (hnR n).2
  choose power_bound_property centralizer_extension ceiling_power_bound_gap_condition_sieve_construction gf_le_k hP using hC
  set Q : ℕ → ℕ := fun n => 2 ^ m / power_bound_property n with q_zero_eq
  have hy : ∀ n, Nonempty (Fin (power_bound_property n) × Fin (Q n) ↪ GaloisField 2 m) := by
    intro n
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_frame_bound]
    exact Nat.mul_div_le (2 ^ m) (power_bound_property n)
  let exponent_q_P : ∀ n, Fin (power_bound_property n) → ℤ → ℕ := fun n t k => if h_bounded_dependence n then ceiling_power_bound_gap_condition_sieve_construction n t k else 0
  let transfer_weight_fn : ∀ n, Fin (centralizer_extension n) → Bool → ℤ → ℕ := fun n t b k => if h_bounded_dependence n then gf_le_k n t b k else 0
  let D : prime_sum_bounded_measurable.combinatorial_data_prime_sum_bounded_measurable (GaloisField 2 m) :=
    ⟨power_bound_property, centralizer_extension, Q, exponent_q_P, transfer_weight_fn, fun n => (hy n).some, fun n => (hy n).some.injective⟩
  set ideal_witness : ℕ := prime_sum_bounded_measurable.threshold_nat β₁ η with threshold_def
  have h_coeff_filter_3 : ∀ n, h_bounded_dependence n → nR n = n := fun n hn => if_pos hn
  have multi_index_state_construction : (ideal_witness : ℝ) * η < β₁ + η :=
    (prime_sum_bounded_measurable.threshold_support_and_bound h_beta1_pos h_cc_nonzero ((hP 0).2.2.2.1 ⟨0, (hP 0).1⟩)).2
  have h_param_ineq_2 : (ideal_witness : ℝ) * η + η ≤ β := by linarith
  have h_valuation_bound : ∀ n t k, D.g n t k ≤ n := by
    intro n t k
    show (if h_bounded_dependence n then ceiling_power_bound_gap_condition_sieve_construction n t k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.1 t).1 k
      rwa [h_coeff_filter_3 n hn] at this
    · exact Nat.zero_le _
  have h_g_le_n_2 : ∀ n t b k, D.g' n t b k ≤ n := by
    intro n t b k
    show (if h_bounded_dependence n then gf_le_k n t b k else 0) ≤ n
    split_ifs with hn
    · have := ((hP n).2.2.2.2.1 t b).1 k
      rwa [h_coeff_filter_3 n hn] at this
    · exact Nat.zero_le _
  have h_degree_index_bound : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < ideal_witness := by
    intro n t k hk
    have hk' : ceiling_power_bound_gap_condition_sieve_construction n t k ≠ 0 ∧ h_bounded_dependence n := by
      by_cases hn : h_bounded_dependence n
      · exact ⟨by simpa [D, exponent_q_P, hn] using hk, hn⟩
      · exact absurd (by simp [D, exponent_q_P, hn]) hk
    exact (prime_sum_bounded_measurable.threshold_support_and_bound h_beta1_pos h_cc_nonzero ((hP n).2.2.2.1 t)).1 k hk'.1
  have g_prime_nonzero_bound : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < ideal_witness := by
    intro n t b k hk
    have hk' : gf_le_k n t b k ≠ 0 ∧ h_bounded_dependence n := by
      by_cases hn : h_bounded_dependence n
      · exact ⟨by simpa [D, transfer_weight_fn, hn] using hk, hn⟩
      · exact absurd (by simp [D, transfer_weight_fn, hn]) hk
    exact (prime_sum_bounded_measurable.threshold_support_and_bound h_beta1_pos h_cc_nonzero ((hP n).2.2.2.2.1 t b)).1 k hk'.1
  have hxa : x ^ a' ≤ x ^ (|a'| + 1) :=
    Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith [le_abs_self a'])
  have power_bound_le : ∀ n, 2 * power_bound_property n ≤ 2 ^ m := by
    intro n
    have h1 := (hP n).2.2.1
    have h2 : (power_bound_property n : ℝ) ≤ x ^ a' := by
      have : ((power_bound_property n + centralizer_extension n : ℕ) : ℝ) = power_bound_property n + centralizer_extension n := by push_cast; ring
      have h3 : (0 : ℝ) ≤ centralizer_extension n := Nat.cast_nonneg _
      linarith
    have h4 : ((2 * power_bound_property n : ℕ) : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
      have := h_power_bound_24
      rw [h_nf_def] at this
      push_cast at this ⊢
      linarith
    exact_mod_cast h4
  have h_log_two_nonneg : β ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have h_theta_param_2 : prime_sum_bounded_measurable.discriminant_support_conditions D ideal_witness K₀ η β :=
    ⟨h_cc_nonzero, h_valuation_bound, h_g_le_n_2, h_degree_index_bound, g_prime_nonzero_bound, by linarith, h_log_two_nonneg, by linarith⟩
  let φ : (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℕ → ℝ := fun τ b n j =>
    if h_bounded_dependence n then prime_sum_bounded_measurable.averaged_partial_seq (fun n => Fin (D.power_bound_property n)) (prime_sum_bounded_measurable.real_valued_g D ideal_witness) D.ρ τ b n j
    else 0
  have valuation_subring_integral : T_ge_ten_pow_eight ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos T_ge_ten_pow_eight) exp_val_le_x; rwa [Real.log_exp] at this
  refine ⟨Real.log x, valuation_subring_integral, η, h_cc_nonzero, by linarith, φ, ?_, ?_, ?_, ?_⟩
  · intro τ b n k
    show 0 ≤ (if h_bounded_dependence n then _ else 0) ∧ (if h_bounded_dependence n then _ else 0) ≤ (n : ℝ)
    split_ifs with hn
    · exact prime_sum_bounded_measurable.evaluation_bounded_by_n D ideal_witness h_valuation_bound τ b n k
    · exact ⟨le_rfl, Nat.cast_nonneg _⟩
  · intro τ b n k hk
    show (if h_bounded_dependence n then _ else 0) = 0
    split_ifs with hn
    · refine prime_sum_bounded_measurable.evaluation_vanishes_beyond_threshold D ideal_witness (fun n t k h => (h_degree_index_bound n t k h).1) τ b n k ?_
      have h1 : ((ideal_witness : ℝ) + 1) * η < ((k : ℝ) + 1) * η := by linarith
      have h2 : (ideal_witness : ℝ) < k := by
        have := lt_of_mul_lt_mul_right h1 h_cc_nonzero.le
        linarith
      exact_mod_cast h2.le
    · rfl
  · intro τ b n hn1 hn2
    have hn : h_bounded_dependence n := by
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at hn1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at hn2
        exact hn2
    have hsum : ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1), φ τ b n k =
        ∑ k ∈ Finset.range (⌊β / η⌋₊ + 1),
          prime_sum_bounded_measurable.averaged_partial_seq (fun n => Fin (D.power_bound_property n)) (prime_sum_bounded_measurable.real_valued_g D ideal_witness) D.ρ τ b n k :=
      Finset.sum_congr rfl fun k _ => if_pos hn
    have left_kernel_of_one_minus_eps : ideal_witness ≤ ⌊β / η⌋₊ + 1 := by
      have h1 : (ideal_witness : ℝ) ≤ β / η := by
        rw [le_div_iff₀ h_cc_nonzero]
        linarith
      have h2 := Nat.le_floor h1
      omega
    rw [hsum, prime_sum_bounded_measurable.sum_evaluation_formula D h_cc_nonzero n (fun t k h => h_degree_index_bound n t k h) (hP n).1 _ left_kernel_of_one_minus_eps τ b]
    have top_val_eq : c₁ * n ≤ weighted_sum_over_range β₁ η (D.g n) := by
      have h1 := (hP n).2.2.2.2.2.1
      have h2 : D.g n = ceiling_power_bound_gap_condition_sieve_construction n := by funext t k; exact if_pos hn
      rw [h2]
      rwa [h_coeff_filter_3 n hn] at h1
    have h_rat_in_o : 2 ^ m ≤ 2 * (Q n * power_bound_property n) := by
      have h1 : 2 ^ m < 2 ^ m / power_bound_property n * power_bound_property n + power_bound_property n := Nat.lt_div_mul_add (by have := (hP n).1; omega)
      show 2 ^ m ≤ 2 * (2 ^ m / power_bound_property n * power_bound_property n)
      have h2 := power_bound_le n
      generalize 2 ^ m / power_bound_property n * power_bound_property n = P at h1 ⊢
      omega
    have hF : (Fintype.card (GaloisField 2 m) : ℝ) = ((2 ^ m : ℕ) : ℝ) := by rw [card_frame_bound]
    have hF0 : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
    have pow_two_le_bound : ((2 ^ m : ℕ) : ℝ) ≤ 2 * ((D.Q n * D.power_bound_property n : ℕ) : ℝ) := by exact_mod_cast h_rat_in_o
    rw [hF]
    have half_r_s_eq : (1 : ℝ) / 2 ≤ ((D.Q n * D.power_bound_property n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hF0]
      linarith
    calc c₁ / 2 * (n : ℝ) = 1 / 2 * (c₁ * n) := by ring
      _ ≤ ((D.Q n * D.power_bound_property n : ℕ) : ℝ) / ((2 ^ m : ℕ) : ℝ) * weighted_sum_over_range β₁ η (D.g n) :=
        mul_le_mul half_r_s_eq top_val_eq (by positivity) (by positivity)
  · intro ι _ approximation_step_frobenius_approximation_convergence num start hnum h_ball_bound_2 hdisj
    have h_cast_le_2 : ∀ i, h_bounded_dependence (num i) := fun i => by
      obtain ⟨h1, h2⟩ := hnum i
      refine ⟨?_, ?_⟩
      · rwa [mul_comm, ← Real.rpow_def_of_pos hx0] at h1
      · rw [show (9 : ℝ) / 10 * Real.log x = Real.log x * 0.9 by ring,
          ← Real.rpow_def_of_pos hx0] at h2
        exact h2
    have hcs : group_indexed_step_sum η φ approximation_step_frobenius_approximation_convergence num start = group_indexed_step_sum η
        (prime_sum_bounded_measurable.averaged_partial_seq (fun n => Fin (D.power_bound_property n)) (prime_sum_bounded_measurable.real_valued_g D ideal_witness) D.ρ) approximation_step_frobenius_approximation_convergence num start := by
      funext τ u
      unfold group_indexed_step_sum
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      funext j
      exact if_pos (h_cast_le_2 i)
    rw [hcs]
    have hhx : h ≤ h * x := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le hx1.le
    have hs0 := h_set_eq_singleton h le_rfl hhx
    have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
    have h_continuous_3 : sc.T = x ^ (c : ℝ) := by rw [eval_nonzero, Real.rpow_natCast]
    have hxc : x ≤ x ^ c := le_self_pow₀ hx1.le (by omega)
    have h_log_finrank_le : Real.log x ≤ x ^ c := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
    have hD : ((Fintype.card w.D : ℕ) : ℝ) = lifted_derivation := by
      rw [term_lbyirp]
      exact congrArg (fun H : additive_combinatorics_sieve.Field.masking_structure L => ((Fintype.card H.D : ℕ) : ℝ)) entropy_uniform_bound
    have h_forall_z : sc.τ = (sc.T ^ (4 * c + 4))⁻¹ := by
      have : ((sc.T ^ c)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * c + 4))⁻¹ := by
        rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]
        ring_nf
      rw [h_sum_elim, hex, this]
    have h_loc_component : sc.τ ≤ (sc.T ^ (4 * c + 4))⁻¹ := le_of_eq h_forall_z
    have forall_decreasing : ∀ a : (L ≃ₐ[ℚ] L) → ℕ → ℝ → NNReal, (∀ τ, decreasing_truncated_sequence_prop sc.n (a τ)) →
        (∀ τ, g.consistent_weighting (a τ)) → (∀ τ m μ, a τ m μ ≤ 1) → Nonempty (w.valuation_lifting sc q a) := by
      intro a ha hon hle
      have opaque_proposition_trivial_proof : (g.K : ℝ) ≤ sc.T := by
        show (K : ℝ) ≤ sc.T
        rw [h_continuous_3]
        exact hKx.trans (Real.rpow_le_rpow_of_exponent_le hx1.le h_c_lower_bound_2)
      have exp_gk_eta_le_t : Real.exp (g.K * g.η) ≤ sc.T := by
        show Real.exp (K * η) ≤ sc.T
        rw [k_eta_bound_2, Real.exp_log hx0, eval_nonzero]
        exact hxc
      obtain ⟨hW, hG, term_dkpmwk⟩ := h_intro_var_17 g le_rfl hhx opaque_proposition_trivial_proof exp_gk_eta_le_t
      have hq := (h_q0_lt_q sc.Y h hs0.log_y_bound_4 height_bound_with_discriminant_height_and_lattice_definitions card_bound_11)
      refine h_m_le_j w sc g (le_of_eq hex.symm) hW hG h_loc_component term_dkpmwk a q ha hon hle ?_ ?_ ?_
      · rw [hs0.n_eq, eval_nonzero]
        exact_mod_cast hq.1
      · rw [hs0.n_eq, hD, h_forall_z, eval_nonzero]
        exact_mod_cast hq.2
      · rw [hD, eval_nonzero]
        exact_mod_cast h_q_exists_3
    have ceil_beta_eq_cast : ((ideal_witness : ℕ) : ℤ) = ceil_beta_over_eta β₁ η := by
      rw [threshold_def, prime_sum_bounded_measurable.threshold_nat]
      exact Int.toNat_of_nonneg (Int.ceil_nonneg (div_nonneg h_beta1_pos.le h_cc_nonzero.le))
    have h_surj_2 : ∀ n : ℕ, x ^ ε ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) → ∀ h' : ℝ,
        galois_siegel_lemma_conditions w c B x sc h' → ∀ τ : L ≃ₐ[ℚ] L, ∀ J : ∀ ν : Fin (D.power_bound_property n) ⊕ Fin (D.centralizer_extension n),
          w.valuation_lifting sc ((fun _ => q) ν)
            fun τ' => grid_function_type.iterative_join (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g n) (D.g' n) τ ν τ')) h' η,
        large_sieve_condition w J (x ^ a')
          (h' * (∑ ν : Fin (D.power_bound_property n) ⊕ Fin (D.centralizer_extension n), ∑ τ' : L ≃ₐ[ℚ] L,
              grid_function_type.wt (grid_function_type.exists_J_prime_halved (galois_indexed_function L (D.g n) (D.g' n) τ ν τ')) η n 0 ideal_witness) *
              Real.log q +
            D.power_bound_property n * h' * n ^ 2 * (integral_valuation_lift * Real.log n + δ / 2 * Real.log x))
          (x ^ (-(A + 2))) := by
      intro n hn1 hn2 h' hs' τ
      have hn : h_bounded_dependence n := ⟨hn1, hn2⟩
      have hgn : D.g n = ceiling_power_bound_gap_condition_sieve_construction n := by funext t k; exact if_pos hn
      have h_result_8 : D.g' n = gf_le_k n := by funext t b k; exact if_pos hn
      rw [hgn, h_result_8]
      intro J
      have hypothesis_ref_2 := (hP n).2.2.2.2.2.2 w entropy_uniform_bound sc h'
        (prime_sum_bounded_measurable.monotone_condition_decreases_exponent L (le_of_max_le_left h_binom_double_le) hx1.le hs') τ q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one J
      rw [h_coeff_filter_3 n hn] at hypothesis_ref_2
      refine prime_sum_bounded_measurable.monotonicity_of_prime_sum_bounded_measurable L hypothesis_ref_2 le_rfl ?_ le_rfl
      rw [ceil_beta_eq_cast]
      have h_below_bound : 0 ≤ h' := le_trans (pow_nonneg (by linarith [sc.sc_T_lower_bound]) _) hs'.t_pow_le_h
      have n1_bound : (1 : ℝ) ≤ n := (Real.one_le_rpow hx1.le hε.le).trans hn1
      have log_le_log_height : 0 ≤ Real.log n := Real.log_nonneg n1_bound
      gcongr
      exact le_max_left _ _
    have x_pow_neg_eta_bound : x ^ (-false_paired_element_from_galois) ≤ η :=
      (Real.rpow_le_rpow_of_exponent_le hx1.le (by rw [eq_def_paired_elem]; linarith [abs_nonneg a'])).trans h_poly_identity_2
    have component_eval := homogeneous_approx_4 x h_x2_le_x η x_pow_neg_eta_bound h_eta_le K k_eta_bound_2 w entropy_uniform_bound sc h
      (prime_sum_bounded_measurable.monotone_condition_decreases_exponent L (le_of_max_le_right h_binom_double_le) hx1.le hs0) q integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one
    have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T := hs0.bound_le_S.trans (by rw [eval_nonzero]; exact h_log_finrank_le)
    have log_support_bound : w.supported_by_K_only ≤ Real.log x := by
      rcases le_or_gt w.supported_by_K_only 1 with h1 | h1
      · linarith
      · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans hs0.bound_le_S
    have hΛ : sc.T ^ 40 ≤ sc.ω.Λ := by
      have h1 := hs0.scale_bound
      have h2 : sc.T ≤ h * sc.T := le_mul_of_one_le_left (by linarith) norm_le_one_2
      calc sc.T ^ 40 ≤ sc.T ^ c := pow_le_pow_right₀ analytic_approx (by omega)
        _ ≤ (h * sc.T) ^ c := pow_le_pow_left₀ (by linarith) h2 c
        _ ≤ sc.ω.Λ := h1
    have h_log_bound_89 : Real.log x * sc.T ^ 3 / (h * x) +
        (1 + d * (Real.log x / β + 1) * integral_valuation_lift) / Real.sqrt x ≤ x ^ ε := by
      have implies_chain_step : sc.T ^ 3 ≤ h := (pow_le_pow_right₀ analytic_approx (by omega : 3 ≤ c)).trans hs0.t_pow_le_h
      have h1 : Real.log x * sc.T ^ 3 / (h * x) ≤ Real.log x / x := by
        rw [div_le_div_iff₀ (mul_pos height_bound_with_discriminant_height_and_lattice_definitions hx0) hx0]
        have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left implies_chain_step log_nonneg_21.le) hx0.le
        calc Real.log x * sc.T ^ 3 * x ≤ Real.log x * h * x := h3
          _ = Real.log x * (h * x) := by ring
      have h2 : (1 : ℝ) ≤ x ^ ε := Real.one_le_rpow hx1.le hε.le
      linarith [hsq]
    exact prime_sum_bounded_measurable.main_inequality_estimate_prime_sum_bounded_measurable L w sc g q D hx1 rfl rfl k_eta_bound_2 h_theta_param_2 height_bound_with_discriminant_height_and_lattice_definitions hε hδ h_divisibility_2 nonneg_bound_2 h_set_eq_singleton forall_decreasing h_surj_2
      (fun ν β' _ _ _ _ block_diagonal_matrix_house_bound_infrastructure h1 h2 h3 st nm ψ h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero D' J left_kernel_of_one_minus_eps => by
        refine (component_eval ν β' block_diagonal_matrix_house_bound_infrastructure h1 h2 h3 st nm ψ h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero D' J left_kernel_of_one_minus_eps).trans ?_
        have h_sub_ne_zero : 0 ≤ ∑ n, (nm n : ℝ) ^ 2 * Real.exp (-((st n : ℝ) * η)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have eval_sum_result := mul_le_mul_of_nonneg_right (le_max_left h_k_zero 0) h_sub_ne_zero
        linarith)
      (fun n => ⟨(hP n).1, by rw [card_frame_bound]; exact power_bound_le n⟩)
      (fun n => by show 2 ^ m / power_bound_property n = _; rw [card_frame_bound])
      (fun n => (hP n).2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))
      h_valuation_bound h_param_ineq_2 beta_ne_zero le_rfl h_eval_eq_zero (by rw [card_frame_bound]; exact approx_eigen_valuation) (by rw [card_frame_bound]; exact fiber_count_indexed)
      (by rw [card_frame_bound, h_continuous_3]; exact h_case)
      (by have h1 := (hP 0).2.2.1; have h0 : (1 : ℝ) ≤ power_bound_property 0 := (by exact_mod_cast (hP 0).1)
          push_cast at h1; linarith [(Nat.cast_nonneg (centralizer_extension 0) : (0 : ℝ) ≤ _)])
      supported_by_k_3 log_support_bound hΛ (by rw [h_continuous_3]; exact h_sum_bound_3)
      (fun n hn => h_log_bound_156.trans (by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx0 ε) hn
        rwa [Real.log_rpow hx0] at this))
      (fun n hn => by
        have h1 : d * integral_valuation_lift * Real.log x ≤ δ / 2 * n :=
          h_unit_decomposition.trans (mul_le_mul_of_nonneg_left hn (by positivity))
        calc d * integral_valuation_lift * Real.log x ^ 2 = (d * integral_valuation_lift * Real.log x) * Real.log x := by ring
          _ ≤ (δ / 2 * n) * Real.log x := mul_le_mul_of_nonneg_right h1 log_nonneg_21.le
          _ = δ / 2 * Real.log x * n := by ring)
      h_ceil h_log_bound_89 ι approximation_step_frobenius_approximation_convergence num start h_cast_le_2 h_ball_bound_2 hdisj

end spectral_character_approximation
