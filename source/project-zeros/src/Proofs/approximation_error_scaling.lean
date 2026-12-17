module

public import Proofs.weight_sieve_construction
public import Proofs.galois_field_instances
public import Proofs.frequency_window_major_arc
public import Proofs.sieve_zeta_extension
public import Proofs.zeta_function_bound
public import Proofs.approximation_transfer_2
public import Proofs.shift_weight_algebra

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates.approximation_error_bounds_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.subexponential_matrix spectral_character_approximation.pairing_pattern_structure.shift_weight_algebra

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

theorem smul_smul_assoc_approximation_error_bounds_4 {Γ : Type} [Fintype Γ] (a b : ℝ≥0) (y : approximation_data_field_sieve_construction w Γ) :
    approximation_data_field_sieve_construction.smul a (approximation_data_field_sieve_construction.smul b y) = approximation_data_field_sieve_construction.smul (a * b) y := by
  apply bundle_section_ext
  funext X
  simp only [approximation_data_field_sieve_construction.smul, smul_smul]

theorem smul_one_eq_self {Γ : Type} [Fintype Γ] (y : approximation_data_field_sieve_construction w Γ) : approximation_data_field_sieve_construction.smul 1 y = y := by
  apply bundle_section_ext
  funext X
  simp only [approximation_data_field_sieve_construction.smul, one_smul]

theorem approximation_error_scaling {σ : Type} [Fintype σ] [DecidableEq σ] (r : ℕ) {q : ℕ} [NeZero q]
    {y y' : approximation_data_field_sieve_construction w (Box fun _ : σ => q)} {e : ℝ} (he : 0 ≤ e) (h : corner_distance_structure y y' e) :
    corner_distance_structure (lift_box_element r y) (lift_box_element r y') (r * Real.sqrt (r + 1) * e) := by
  unfold lift_box_element
  refine approx_error_monotone (corner_distance_structure.preimage_2 _ (corner_distance_structure.iInf_mem_x fun l : Fin (r + 1) => corner_distance_structure.smul _ h)) ?_
  have hl : ∀ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2 ≤ ((r : ℝ) * e) ^ 2 := by
    intro l
    have h1 : (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) ≤ r := by
      rw [NNReal.coe_natCast]
      exact_mod_cast Nat.sub_le r l
    have h0 : 0 ≤ (((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e := mul_nonneg (NNReal.coe_nonneg _) he
    exact pow_le_pow_left₀ h0 (mul_le_mul_of_nonneg_right h1 he) 2
  calc Real.sqrt (∑ l : Fin (r + 1), ((((r - (l : ℕ) : ℕ) : ℝ≥0) : ℝ) * e) ^ 2)
      ≤ Real.sqrt (∑ _l : Fin (r + 1), ((r : ℝ) * e) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun l _ => hl l)
    _ = r * Real.sqrt (r + 1) * e := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul (by positivity), Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg r) he)]
        push_cast
        ring

theorem main_approximation_bound_approximation_error_bounds_4 {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {h η : ℝ} {P : σ → grid_function_type}
    {q Q : ℕ} [NeZero q] [NeZero Q] {D R o ε : ℝ} (st : approximation_data_admissible_function_sieve w sc h η P (fun _ => q) D R o ε)
    (hT : zmod_equidistribution_main.sieve_condition sc) (h_q_exists_3 : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ)) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (pair_second_component : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (h_decomp_12 : ∀ a, w.field_sieve_data sc Q ((P a).iterative_join h η))
    (J : ∀ a, w.field_sieve_data sc q ((P a).iterative_join h η)) :
    corner_distance_structure st.y (approximation_data_field_sieve_construction.iInf_mem_x fun a => (J a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)
      (ε * Real.sqrt (Fintype.card σ) + 2 / sc.T * Real.sqrt (Fintype.card σ)) := by
  have hc : ∀ a, corner_distance_structure (st.ζ a).toapproximation_data_field_sieve_construction (J a).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (2 / sc.T) := by
    intro a
    obtain ⟨ζ, hζ, -⟩ := zmod_equidistribution_main.exists_zeta_with_given_properties hT h_q_exists_3 (J a)
    have h1 := zmod_equidistribution_main.zeta_function_bound_zmod_equidistribution_main hQ pair_second_component (h_decomp_12 a) (st.ζ a) ζ
    rw [hζ] at h1
    exact h1
  refine distance_triangle st.Z_satisfies_relation (approx_error_monotone (corner_distance_structure.iInf_mem_x hc) (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (div_nonneg (by norm_num) (le_trans (by norm_num) sc.sc_T_lower_bound))]
  ring


theorem exp_window_index_bounds {η : ℝ} (hη : 0 < η) {k : ℤ}
    (hk : 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) : 0 ≤ k ∧ k < log_threshold_exponent η := by
  obtain ⟨h1, h2⟩ := hk
  constructor
  · by_contra hneg
    push_neg at hneg
    have h3 : (k : ℝ) * η < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hη
    have h4 : Real.exp (k * η) < 1 := by
      have h5 := Real.exp_lt_exp.mpr h3
      rwa [Real.exp_zero] at h5
    linarith
  · have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
      rw [← Real.log_exp (((k : ℝ) + 1) * η)]
      exact Real.log_le_log (Real.exp_pos _) h2
    have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h5 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have reduction_coordinate_height_dichotomy : Real.log 1.8 / η ≤ (log_threshold_exponent η : ℝ) := by
      unfold log_threshold_exponent
      exact Int.le_ceil _
    have h7 : (k : ℝ) + 1 < (log_threshold_exponent η : ℝ) := lt_of_lt_of_le h5 reduction_coordinate_height_dichotomy
    have z_sub_x_ne_zero : k + 1 < log_threshold_exponent η := by exact_mod_cast h7
    omega

theorem support_finite_window {η : ℝ} (hη : 0 < η) {m : ℕ} {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (grid_function_type.exists_J_prime_halved g).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := by
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [grid_function_type.exists_J_prime_halved]
    by_cases h1 : j < g k <;> by_cases h2 : j' < g k <;> simp [h1, h2] <;> omega
  · simp only [grid_function_type.exists_J_prime_halved]
    split_ifs <;> simp
  · simp only [grid_function_type.exists_J_prime_halved]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [grid_function_type.exists_J_prime_halved] at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 with h1
    · exact exp_window_index_bounds hη (hg k (by omega))
    · exact absurd rfl kernel_nonzero_2

theorem support_finite_window_r {η : ℝ} (hη : 0 < η) {m r : ℕ} (hr : 1 ≤ r) {g : ℤ → ℕ} (hgm : ∀ k, g k ≤ m)
    (hg : ∀ k, g k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) (l : ℕ) :
    (piecewise_linear_weight_sieve_construction_estimates r g l).valid_encoding_structure_conditional_midpoint_protocol m 0 (log_threshold_exponent η) := by
  have hpos : (0 : ℝ≥0) < 10 * r := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
    positivity
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · simp only [piecewise_linear_weight_sieve_construction_estimates]
    by_cases h2 : j' < g k
    · have h1 : j < g k := lt_of_le_of_lt hjj' h2
      rw [if_pos h2, if_pos h1]
      apply (div_le_div_iff_of_pos_right hpos).mpr
      have hN : 5 * r + (r - (l + j')) - (l + j' + 1 - g k) ≤ 5 * r + (r - (l + j)) - (l + j + 1 - g k) := by
        omega
      exact_mod_cast hN
    · rw [if_neg h2]
      exact zero_le'
  · simp only [piecewise_linear_weight_sieve_construction_estimates]
    split_ifs
    · rw [div_le_one hpos]
      have hN : 5 * r + (r - (l + j)) - (l + j + 1 - g k) ≤ 10 * r := by omega
      exact_mod_cast hN
    · exact zero_le_one
  · simp only [piecewise_linear_weight_sieve_construction_estimates]
    have := hgm k
    rw [if_neg (by omega)]
  · simp only [piecewise_linear_weight_sieve_construction_estimates] at kernel_nonzero_2
    split_ifs at kernel_nonzero_2 with h1
    · exact exp_window_index_bounds hη (hg k (by omega))
    · exact absurd rfl kernel_nonzero_2

theorem algebraic_inequality_bound_approximation_error_bounds_4 {r C C₄ ε o h T s t u v v₁ τ : ℝ} (hr : 1 ≤ r) (h_transfer_bound : 1 ≤ C₄) (hC : 2 * C₄ ≤ C)
    (hε : 0 ≤ ε) (ho : 0 ≤ o) (hs : 1 ≤ s) (ht : 1 ≤ t) (hT : 0 < T) (hh : 0 < h) (hu : u ≤ τ)
    (t_in_weight_le : 1 / T ≤ τ) (h_inv_bound_3 : 1 / h ≤ τ) (hτ : 100 * τ ≤ v) (hv₁ : 100 * v₁ ≤ v) (h_rpow_nonneg_5 : 0 ≤ v₁) :
    (10 * r)⁻¹ * (3 * (4 * (C₄ * r ^ 2 * o + u) + 4 / (2 / 5 * h)) +
        3 * (4 * (r * t * (ε * s + 2 / T * s)) + 2 / (2 / 5 * h)) + v₁ * (s * t)) ≤
      (C * ε + C * r ^ 2 * o + v) * (s * t) := by
  have hr0 : 0 < r := by linarith
  have hP : 1 ≤ s * t := one_le_mul_of_one_le_of_one_le hs ht
  have g_nonzero_tau : 0 ≤ τ := le_trans (by positivity) t_in_weight_le
  have norm_le_one_2 : 4 / (2 / 5 * h) = 10 * (1 / h) := by field_simp <;> ring
  have h_infimum : 2 / (2 / 5 * h) = 5 * (1 / h) := by field_simp <;> ring
  have iterated_tower_bounds_2 : 2 / T * s = 2 * (1 / T) * s := by ring
  rw [norm_le_one_2, h_infimum, iterated_tower_bounds_2, inv_mul_le_iff₀ (by positivity)]
  have valuation_compat_3 : 0 ≤ C := by linarith
  have h_smooth_nonneg : 0 ≤ s * t := by linarith
  have hx1 : 12 * (C₄ * r ^ 2 * o) ≤ 10 * r * (C * r ^ 2 * o) * (s * t) := by
    have witness_exists_4 : C ≤ r * C := le_mul_of_one_le_left valuation_compat_3 hr
    have h1b : r * C ≤ r * C * (s * t) := le_mul_of_one_le_right (by positivity) hP
    have h1 : 12 * C₄ ≤ 10 * r * C * (s * t) := by nlinarith
    have h2 : 0 ≤ r ^ 2 * o := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) h2]
  have hx2 : 12 * r * t * ε * s ≤ 10 * r * (C * ε) * (s * t) := by
    have h1 : 0 ≤ r * ε * (s * t) := by positivity
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 10 * C - 12 by linarith) h1]
  have hx3 : 24 * r * t * (1 / T) * s ≤ 24 * r * τ * (s * t) := by
    have h1 : 0 ≤ r * (s * t) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr t_in_weight_le) h1]
  have h_x_le_shift : 12 * u + 30 * (1 / h) + 15 * (1 / h) ≤ 57 * τ := by linarith
  have cons_le_sum_pairs : 0 ≤ v := by linarith
  have h_pow_five : 57 * τ + 24 * r * τ * (s * t) + v₁ * (s * t) ≤ 10 * r * v * (s * t) := by
    have h3 : 0 ≤ r * (s * t) := by positivity
    have h4 : 1 ≤ r * (s * t) := one_le_mul_of_one_le_of_one_le hr hP
    have h1 : 57 * τ ≤ 57 * r * τ * (s * t) := by nlinarith [mul_nonneg g_nonzero_tau (sub_nonneg.mpr h4)]
    have h2 : v₁ * (s * t) ≤ r * v₁ * (s * t) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) (mul_nonneg h_rpow_nonneg_5 h_smooth_nonneg)]
    nlinarith [mul_nonneg h3 (sub_nonneg.mpr hτ), mul_nonneg h3 (sub_nonneg.mpr hv₁), mul_nonneg h3 cons_le_sum_pairs]
  nlinarith [hx1, hx2, hx3, h_x_le_shift, h_pow_five]

end spectral_character_approximation.sieve_construction_estimates.approximation_error_bounds_2
