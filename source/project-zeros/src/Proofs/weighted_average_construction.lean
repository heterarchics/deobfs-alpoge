module
public import Proofs.step_count_height_bounds
public import Proofs.zeta_approximation_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.weighted_average_construction_2

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

variable {Φ : Type}

def weighted_average_construction (h η β : ℝ) (r : ℕ) (k₀ : ℤ) (x : integral_section_main Φ β r) : grid_function_type := fun j k =>
  (((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k +
      conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k) / (((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r)

theorem truncation_bounded_antitone_vanishing {η : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    (∀ j k, sieve_construction_estimates.op_a r η k₀ i j k ≤ 1) ∧ (∀ k, Antitone fun j => sieve_construction_estimates.op_a r η k₀ i j k) ∧
      ∀ j k, r ≤ j → sieve_construction_estimates.op_a r η k₀ i j k = 0 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨fun j k => ?_, fun k j j' j_eq_j_prime => ?_, fun j k hj => ?_⟩
  · unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  · dsimp only
    unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
    split_ifs <;> first
      | exact Real.toNNReal_le_toNNReal (by gcongr)
      | exact le_refl _
      | exact zero_le
      | omega
  · have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr']
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have iterated_ratio_eq_g : ¬ j < r := by omega
    unfold sieve_construction_estimates.op_a sieve_construction_estimates.linear_decay_profile
    split_ifs <;> simp_all

theorem smooth_weight_transfer {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) {k : ℤ}
    (hk : exponential_in_beta_band h η β k) : index_in_range η k₀ k := by
  obtain ⟨h1, h2⟩ := hk
  have hh := hN.h_pos
  have hη := hN.h_eta_pos_4
  have hβ := hN.beta_bound_4
  have beta_ne_zero := hN.beta_pos_x
  unfold scaled_height at h1 h2
  unfold exponential_scale at h2
  have he1 : 1 < Real.exp (k * η) := by
    have e : 7 / 5 * h * (1 - β) = h * (7 / 5 * (1 - β)) := by ring
    rw [e] at h1
    have := le_of_mul_le_mul_left h1 hh
    linarith
  have h_k_pos : (0 : ℝ) < k := by
    by_contra hc
    push Not at hc
    have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hη.le
    have := Real.exp_le_one_iff.mpr this
    linarith
  have transition_matrix_existence : (0 : ℤ) < k := by exact_mod_cast h_k_pos
  refine ⟨le_trans hN.k_nonpositive transition_matrix_existence.le, ?_⟩
  have e2_intertwining : Real.exp ((k + 1) * η) < 2 := by
    have e : 7 / 5 * h * (1 + β) = h * (7 / 5 * (1 + β)) := by ring
    rw [e] at h2
    have := le_of_mul_le_mul_left h2 hh
    linarith
  have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact e2_intertwining
  have h4 : (k : ℝ) < Real.log 2 / η := by
    rw [lt_div_iff₀ hη]
    nlinarith
  exact Int.lt_ceil.mpr h4

theorem weight_construction_from_element {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) (x : integral_section_main Φ β r) :
    (weighted_average_construction h η β r k₀ x).valid_encoding_structure_conditional_midpoint_protocol r k₀ (log_two_over_eta_ceil η) := by
  obtain ⟨hle, hanti, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := truncation_bounded_antitone_vanishing (η := η) (k₀ := k₀) hN.h_r_ge_one_2 (x.1.2 : ℕ)
  have hr := hN.h_r_ge_one_2
  have complex_sign_to_zmod2 : ∀ j k, weighted_average_construction h η β r k₀ x j k =
      (((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k +
        conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k) / (((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) :=
    fun j k => rfl
  have h_antitone : ∀ k, Antitone fun j => conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k := by
    intro k j j' j_eq_j_prime
    dsimp only
    unfold conditional_selector
    split_ifs <;> first | exact hanti k j_eq_j_prime | exact le_refl _ | exact zero_le | omega
  have h_antitone_count : ∀ k, Antitone fun j => conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k := by
    intro k j j' j_eq_j_prime
    dsimp only
    unfold conditional_weight_function
    split_ifs <;> first
      | exact mul_le_mul_of_nonneg_left (hanti k j_eq_j_prime) zero_le
      | exact Nat.cast_le.mpr (by omega)
      | exact zero_le
      | exact le_refl _
      | omega
  have hb_upper_bound_by_iterated_power : ∀ j k, conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k ≤ 1 := by
    intro j k
    unfold conditional_selector
    split_ifs
    · exact hle j k
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  have hc_le : ∀ j k, conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k ≤ 2 * r := by
    intro j k
    unfold conditional_weight_function
    split_ifs
    · calc (r : ℝ≥0) * sieve_construction_estimates.op_a r η k₀ x.1.2 j k ≤ r * 1 := mul_le_mul_of_nonneg_left (hle j k) zero_le
        _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (zero_le) one_le_two
    · have : ((2 * r - j : ℕ) : ℝ≥0) ≤ ((2 * r : ℕ) : ℝ≥0) := Nat.cast_le.mpr (by omega)
      exact this.trans_eq (by push_cast; ring)
    · exact zero_le
    · exact zero_le
  have corollary_Q : ∀ j k, r ≤ j → conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have iterated_ratio_eq_g : ¬ j < r := by omega
    unfold conditional_selector
    split_ifs <;> simp_all
  have hc0 : ∀ j k, r ≤ j → conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) j k = 0 := by
    intro j k hj
    have iterated_ratio_eq_g : ¬ j < r := by omega
    unfold conditional_weight_function
    split_ifs <;> simp_all
  have hoff : ∀ k, ¬ (k₀ ≤ k ∧ k < log_two_over_eta_ceil η) → ¬ exponential_in_beta_band h η β k ∧ ¬ index_in_range η k₀ k :=
    fun k hk => ⟨fun hI => hk (smooth_weight_transfer hN hI), hk⟩
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k kernel_nonzero_2 => ?_⟩
  · intro j j' j_eq_j_prime
    dsimp only
    rw [complex_sign_to_zmod2, complex_sign_to_zmod2]
    gcongr
    · exact h_antitone k j_eq_j_prime
    · exact h_antitone_count k j_eq_j_prime
  · rw [complex_sign_to_zmod2]
    refine div_le_one_of_le₀ (add_le_add ?_ (hc_le j k)) (zero_le)
    exact mul_le_of_le_one_right (zero_le) (hb_upper_bound_by_iterated_power j k)
  · rw [complex_sign_to_zmod2, corollary_Q j k hj, hc0 j k hj]
    simp
  · by_contra hk
    obtain ⟨hI, hW⟩ := hoff k hk
    apply kernel_nonzero_2
    rw [complex_sign_to_zmod2]
    unfold conditional_selector conditional_weight_function
    simp [hI, hW]

theorem scalar_multiple_identity {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : large_params_struct h η β r k₀) (x : integral_section_main Φ β r) :
    ((((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) • weighted_average_construction h η β r k₀ x) =
      (total_step_count β r : ℝ≥0) • compute_weighted_sum (β := β) h η k₀ x := by
  have hr := hN.h_r_ge_one_2
  have radius_bound_2 : (0 : ℝ≥0) < 2 * r := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr
    positivity
  have hc : (((ceiling_step_count β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (zero_le) radius_bound_2).ne'
  have hρ : (total_step_count β r : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold total_step_count; omega)
  funext j k
  simp only [Pi.smul_apply, smul_eq_mul, weighted_average_construction, compute_weighted_sum, main_approximation_existence]
  rw [mul_div_cancel₀ _ hc, mul_div_cancel₀ _ hρ]

end spectral_character_approximation.main_sieve_estimate.weighted_average_construction_2
