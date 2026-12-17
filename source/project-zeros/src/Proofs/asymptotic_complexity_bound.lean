module

public import Proofs.root_monotonicity_diophantine
public import Proofs.main_inequality_variants

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.extension_existence_and_fiber_construction

open additive_combinatorics_sieve

theorem real_pow_nat_mul_exponent {T : ℝ} (hT : 0 ≤ T) (k : ℕ) (a : ℝ) (ha : a = (k : ℝ) / 10 ^ 5) :
    T ^ a = (T ^ (1 / 10 ^ 5 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT, ha]
  congr 1
  ring

set_option maxHeartbeats 800000 in
theorem asymptotic_complexity_bound : ∀ c' : ℕ, ∃ h_threshold C₀ : ℕ, ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, h_threshold ≤ ce → ∃ c : ℕ,
    ∀ {B x witt_vector_root_data Θ : ℝ} {sc : sieve_parameter_context} {h η : ℝ} {σ : Type} [Fintype σ] [Nonempty σ] {e ex N : ℕ}
      {D o ε Λ : ℝ} {W : σ → ℝ},
    1 ≤ x → partial_rref_form ce c C₀ B x witt_vector_root_data Θ sc h η (2 * Fintype.card σ) → 0 ≤ D → D ≤ h * Θ → 0 ≤ o →
    o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 / 2 → 0 ≤ Λ → Λ ≤ Θ → ex ≤ e →
    3 * sc.n * Real.log sc.Y ≤ ex * Real.log 2 → (e : ℝ) * Real.log 2 ≤ witt_vector_root_data → Θ ^ 25 ≤ N →
    (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → (∀ i, 0 ≤ W i ∧ W i ≤ sc.n) →
    witt_vector_root_data ≤ sc.T / 4 ∧ (5 * sc.n : ℝ) * Real.log 2 ≤ sc.T / 4 ∧ 100 ≤ (e : ℝ) * Real.log 2 ∧ sc.n * Real.log sc.Y ≤ e * Real.log 2 ∧
      Θ ^ 20 ≤ N ∧ (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) ∧
      (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ ((2 ^ (5 * sc.n) : ℕ) : ℝ) ∧
      ((2 ^ (5 * sc.n) : ℕ) : ℝ) * (h * sc.T) ^ (2 * c') ≤ ((2 ^ e : ℕ) : ℝ) ∧
      1 ≤ Θ ^ 3 * Real.sqrt N ∧ Θ ^ 3 * Real.sqrt N ≤ sc.T ∧ N * D + h ≤ h * sc.T ∧
      Real.sqrt N * o + 1 / sc.T ≤ (Θ ^ 10)⁻¹ ∧ ε + η ≤ 1 ∧ 1 ≤ h * sc.T ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T ≤ sc.T ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) ≤
        h * sc.T ^ 2 / 10 ^ 9 ∧
      2 * N * ∑ _i : σ, Real.log ((2 ^ e : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      N * Λ + 2 * Θ ^ 10 ≤ Θ ^ 11 * N ∧
      2 * (Θ ^ 3 * Real.sqrt N) + Θ ^ 11 * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * Real.log sc.T +
          sc.T⁻¹ ≤ Θ ^ 13 * Real.sqrt N ∧
      (N * D + h) - N * ∑ i, h * W i *
          ((e : ℝ) * Real.log 2 - Real.log ((2 ^ (5 * sc.n) : ℕ) : ℝ) - (2 * c' + 1) * Real.log (h * sc.T)) +
        ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) * h *
          (20 * (ε + η) * sc.n * ((e : ℝ) * Real.log 2) ^ 2 + 10 / ((e : ℝ) * Real.log 2)) +
        sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤
        N * (D - h * (∑ i, W i) * e * Real.log 2) +
          C * h * Fintype.card σ * N * (sc.n ^ 2 + ε * sc.n * (e * Real.log 2) ^ 2) ∧
      (Real.sqrt N * o + 1 / sc.T) + 2 / sc.T + 2 * sc.T⁻¹ ≤ Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ)) := by
  intro c'
  obtain ⟨h_threshold, hce⟩ := existence_of_parameters_with_bounds_diophantine_sieve_existence 20
  refine ⟨h_threshold, 20, 1000, by norm_num, fun ce h_goal => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce h_goal
  refine ⟨max c₁ (2 * c' + 1), ?_⟩
  intro B x witt_vector_root_data Θ sc h η σ _ _ e ex N D o ε Λ W hx hS hD0 h_obtain_mid h_o_nonneg hole hε0 h_epsilon_bound_3 h_norm_nonzero h_lambda_le_d hex h_sep he h_inner_product_bound_7 h_meet_step hW
  obtain ⟨-, -, height_product_bound, h_proximity, h_lo_bounded, -, -, -, h_extra_condition, h_analyticity_2⟩ :=
    hc₁ hx (hS.mono hx (le_max_left _ _) le_rfl le_rfl)
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have h_t_pos_2 : (0 : ℝ) < sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) ≤ sc.T := h_t_pos_2.le
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have norm_le_one_2 : (1 : ℝ) ≤ h := (one_le_pow₀ analytic_approx).trans h_analyticity_2
  have height_bound_with_discriminant_height_and_lattice_definitions : (0 : ℝ) < h := by linarith
  have h_theta_ge_100 : (100 : ℝ) ≤ Θ := hS.step.ge
  have h_cast_nonneg_4 : (0 : ℝ) ≤ Θ := by linarith
  have h_defect_lower_bound : (1 : ℝ) ≤ Θ := by linarith
  have h_lower_bound_15 : (100 : ℝ) ≤ witt_vector_root_data := hS.h_lower_bound_31
  have b_field : witt_vector_root_data ≤ Θ := hS.w_le_theta
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hS.step.h_threshold_8
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ sc.n := by linarith
  have from_membership : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have transition_matrix_existence : (0 : ℝ) ≤ Fintype.card σ := by linarith
  have h_cf_mul_theta : 2 * (Fintype.card σ : ℝ) ≤ Θ := by
    have := hS.step.names
    push_cast at this
    linarith
  have h_cc_nonzero : 0 < η := hS.h_eta_pos_4
  have eta_le_one : η ≤ 1 / 10000 := hS.step.eta_le_s_neg_three
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h_log_bound_51 : Real.log (h * sc.T) = Real.log h + Real.log sc.T := Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' h_t_pos_2.ne'
  have h_lt_ne_zero : 0 ≤ Real.log sc.T := Real.log_nonneg analytic_approx
  have h_log_bound_12 : 0 ≤ Real.log h := Real.log_nonneg norm_le_one_2
  have h_ball_bound_3 : Real.log (h * sc.T) ≤ witt_vector_root_data := hS.hT
  have corollary_Q : 0 ≤ Real.log (h * sc.T) := by rw [h_log_bound_51]; linarith
  have hc : (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ sc.n := by
    have h2 : (2 * (c' : ℝ) + 1) ≤ ((max c₁ (2 * c' + 1) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right c₁ (2 * c' + 1)
    exact (mul_le_mul_of_nonneg_right h2 corollary_Q).trans hS.log_bound_31
  have h_tower_growth : 0 ≤ (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) := mul_nonneg (by positivity) corollary_Q
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = sc.T ^ (1 / 10 ^ 5 : ℝ) := ⟨_, rfl⟩
  rw [← hq] at h_extra_condition
  have house_pow_le_pow_house : ∀ (k : ℕ) (a : ℝ), a = (k : ℝ) / 10 ^ 5 → sc.T ^ a = q ^ k := fun k a ha => by
    rw [hq]; exact real_pow_nat_mul_exponent valuation_subring_integral k a ha
  have zero_character_bounded_denominator : 0 ≤ q := by rw [hq]; exact Real.rpow_nonneg valuation_subring_integral _
  have h_witness_7 : sc.T = q ^ 100000 := by
    rw [← house_pow_le_pow_house 100000 1 (by norm_num), Real.rpow_one]
  have h_q0_lt_q : (10 : ℝ) ^ 40 ≤ q := by
    calc (10 : ℝ) ^ 40 = 100 ^ 20 := by norm_num
      _ ≤ Θ ^ 20 := pow_le_pow_left₀ (by norm_num) h_theta_ge_100 20
      _ ≤ q := h_extra_condition
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := le_trans (by norm_num) h_q0_lt_q
  have pos_power_term : (0 : ℝ) < q := by linarith
  have pow_le_base : ∀ i j : ℕ, i ≤ j → q ^ i ≤ q ^ j := fun i j hij => pow_le_pow_right₀ integral_valued_implies_bounded_denominator hij
  have pow_le_sc : ∀ i j : ℕ, i ≤ j → Θ ^ i ≤ Θ ^ j := fun i j hij => pow_le_pow_right₀ h_defect_lower_bound hij
  have h_q_exists_3 : q ≤ sc.T := by rw [h_witness_7]; exact le_self_pow₀ integral_valued_implies_bounded_denominator (by norm_num)
  have h_theta_bound_8 : ∀ i : ℕ, i ≤ 20 → Θ ^ i ≤ q := fun i hi => (pow_le_sc i 20 hi).trans h_extra_condition
  have h_theta_le_q : Θ ≤ q := by simpa using h_theta_bound_8 1 (by norm_num)
  have hN1 : (1 : ℝ) ≤ N := (one_le_pow₀ h_defect_lower_bound).trans h_inner_product_bound_7
  have h_log_le_transfer : (N : ℝ) ≤ q ^ 50 := h_meet_step.trans (le_of_eq (house_pow_le_pow_house 50 (1 / 2000) (by norm_num)))
  have h_sqrt_nonneg_11 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have h_size_bound_4 : (1 : ℝ) ≤ Real.sqrt N := by simpa using Real.sqrt_le_sqrt hN1
  have h_sqrt_bound_23 : Real.sqrt N ≤ q ^ 25 := by
    calc Real.sqrt N ≤ Real.sqrt ((q ^ 25) ^ 2) := Real.sqrt_le_sqrt (by convert h_log_le_transfer using 1; ring)
      _ = q ^ 25 := Real.sqrt_sq (pow_nonneg zero_character_bounded_denominator _)
  have linear_le_tower := Real.log_two_gt_d9
  have h_log_two_2 := Real.log_two_lt_d9
  have hTY : sc.T ≤ sc.Y := height_product_bound.trans (h_proximity.trans h_lo_bounded)
  have hY : (2 : ℝ) ^ 25 ≤ sc.Y := by
    have : (2 : ℝ) ^ 25 ≤ q := le_trans (by norm_num) h_q0_lt_q
    linarith
  have h_extra_bound_2 : 25 * Real.log 2 ≤ Real.log sc.Y := by
    have := Real.log_le_log (by norm_num) hY
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have h_param_bound_5 : (sc.n : ℝ) * Real.log sc.Y ≤ witt_vector_root_data := hS.param_b_n_k_product
  have h_log_ineq_6 : (sc.n : ℝ) * (25 * Real.log 2) ≤ sc.n * Real.log sc.Y := mul_le_mul_of_nonneg_left h_extra_bound_2 quadratic_form_real_part_nonnegativity
  have n_le_theta : (sc.n : ℝ) ≤ Θ := by
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log sc.Y by linarith) quadratic_form_real_part_nonnegativity
    linarith
  have ex_log_two_le_e_log_two : (ex : ℝ) * Real.log 2 ≤ e * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hex) (by linarith)
  have hE : (100 : ℝ) ≤ e * Real.log 2 := by
    have := mul_le_mul_of_nonneg_right hn2 (show (0 : ℝ) ≤ Real.log 2 by linarith)
    linarith
  have h_e_eq_zero : (0 : ℝ) ≤ e * Real.log 2 := by linarith
  have product_le_theta : (e : ℝ) * Real.log 2 ≤ Θ := he.trans b_field
  have hundred_s_le_pow : (75 * sc.n : ℝ) * Real.log 2 ≤ e * Real.log 2 := by linarith
  have h7 : 7 * sc.n ≤ e := by
    have : (75 * sc.n : ℝ) ≤ e := le_of_mul_le_mul_right hundred_s_le_pow (by linarith)
    have : (7 * sc.n : ℝ) ≤ e := by linarith
    exact_mod_cast this
  have h_dichotomy_right : η * ((e : ℝ) * Real.log 2) ^ 2 ≤ 1 := by
    have eta_bound := hS.eta_bound_7
    rw [Real.rpow_neg (by linarith), Real.rpow_natCast] at eta_bound
    have implies_euclidean_plane : ((e : ℝ) * Real.log 2) ^ 2 ≤ witt_vector_root_data ^ 20 :=
      (pow_le_pow_left₀ h_e_eq_zero he 2).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc η * ((e : ℝ) * Real.log 2) ^ 2 ≤ (witt_vector_root_data ^ 20)⁻¹ * witt_vector_root_data ^ 20 :=
          mul_le_mul eta_bound implies_euclidean_plane (sq_nonneg _) (inv_nonneg.2 (pow_nonneg (by linarith) _))
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero _ (show (0 : ℝ) < witt_vector_root_data by linarith).ne')
  have h_log_bound_132 : Real.log sc.T ≤ Θ := by rw [h_log_bound_51] at h_ball_bound_3; linarith
  have theta_le_sc_2 : 4 * Θ ≤ sc.T := by
    have : Θ ^ 2 ≤ q := h_theta_bound_8 2 (by norm_num)
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Θ by linarith) h_cast_nonneg_4
    linarith
  have hsum : ∀ X : ℝ, ∑ i, h * W i * X = h * (∑ i, W i) * X := fun X => by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  have h_sum_nonneg_15 : 0 ≤ ∑ i, W i := Finset.sum_nonneg fun i _ => (hW i).1
  have sum_w_bound : ∑ i, W i ≤ (Fintype.card σ : ℝ) * sc.n := by
    calc ∑ i, W i ≤ ∑ _i : σ, (sc.n : ℝ) := Finset.sum_le_sum fun i _ => (hW i).2
      _ = (Fintype.card σ : ℝ) * sc.n := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hA : Real.log ((2 : ℝ) ^ (5 * sc.n)) = 5 * sc.n * Real.log 2 := by
    rw [Real.log_pow]; push_cast; ring
  have prod_in_weight_submodule : 5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T) ≤ 5 * sc.n := by
    have := mul_le_mul_of_nonneg_left h_log_two_2.le quadratic_form_real_part_nonnegativity
    linarith
  have hQ : (N : ℝ) * h * ((∑ i, W i) * (5 * (sc.n : ℝ) * Real.log 2 + (2 * (c' : ℝ) + 1) * Real.log (h * sc.T))) ≤
      (N : ℝ) * h * (((Fintype.card σ : ℝ) * sc.n) * (5 * sc.n)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul sum_w_bound prod_in_weight_submodule (add_nonneg (mul_nonneg (by positivity) (by linarith)) h_tower_growth)
      (by positivity)) (mul_nonneg valuation_bound_submodule_2 height_bound_with_discriminant_height_and_lattice_definitions.le)
  have hcard : (((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ) ≤ Θ * N := by
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith) valuation_bound_submodule_2
  have h_support_subset_7 : Real.sqrt Θ ≤ Θ / 10 := by
    rw [show Θ / 10 = Real.sqrt ((Θ / 10) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    have lam_ge_hundred : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_theta_ge_100 h_cast_nonneg_4
    exact Real.sqrt_le_sqrt (by rw [div_pow, show (10 : ℝ) ^ 2 = 100 by norm_num]; linarith)
  have half_pow_sq : Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Θ / 10 * Real.sqrt N := by
    calc Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) ≤ Real.sqrt (Θ * N) := Real.sqrt_le_sqrt hcard
      _ = Real.sqrt Θ * Real.sqrt N := Real.sqrt_mul h_cast_nonneg_4 _
      _ ≤ Θ / 10 * Real.sqrt N := mul_le_mul_of_nonneg_right h_support_subset_7 h_sqrt_nonneg_11
  have hX : Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T ≤
      Θ ^ 13 * Real.sqrt N / 10 := by
    calc Θ ^ 11 * Real.sqrt ((((Fintype.card σ + Fintype.card σ) * N : ℕ) : ℝ)) * Real.log sc.T
        ≤ Θ ^ 11 * (Θ / 10 * Real.sqrt N) * Θ :=
          mul_le_mul (mul_le_mul_of_nonneg_left half_pow_sq (pow_nonneg h_cast_nonneg_4 _)) h_log_bound_132 h_lt_ne_zero
            (mul_nonneg (pow_nonneg h_cast_nonneg_4 _) (mul_nonneg (by linarith) h_sqrt_nonneg_11))
      _ = Θ ^ 13 * Real.sqrt N / 10 := by ring
  have h_ten_le_pow13 : 0 ≤ Θ ^ 13 * Real.sqrt N := mul_nonneg (pow_nonneg h_cast_nonneg_4 _) h_sqrt_nonneg_11
  have h_cubic_bound_13 : 20 * (Θ ^ 3 * Real.sqrt N) ≤ Θ ^ 13 * Real.sqrt N := by
    have h_pow_le_pow_48 : (20 : ℝ) ≤ Θ ^ 10 := by
      have := pow_le_sc 1 10 (by norm_num); simp only [pow_one] at this; linarith
    have := mul_le_mul_of_nonneg_right h_pow_le_pow_48 (mul_nonneg (pow_nonneg h_cast_nonneg_4 3) h_sqrt_nonneg_11)
    linarith
  have h_theta_pow_thirteen_le : Θ ^ 13 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (h_theta_bound_8 13 (by norm_num)) h_sqrt_bound_23 h_sqrt_nonneg_11 zero_character_bounded_denominator
  have h_t : sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ h := by
    have hl : Real.log (h * sc.T ^ 2) ≤ sc.T := by
      rw [Real.log_mul height_bound_with_discriminant_height_and_lattice_definitions.ne' (pow_pos h_t_pos_2 2).ne', Real.log_pow]
      push_cast
      rw [h_log_bound_51] at h_ball_bound_3
      linarith
    calc sc.T ^ 6 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 6 * sc.T := mul_le_mul_of_nonneg_left hl (pow_nonneg valuation_subring_integral 6)
      _ = sc.T ^ 7 := by ring
      _ ≤ sc.T ^ 20 := pow_le_pow_right₀ analytic_approx (by norm_num)
      _ ≤ h := h_analyticity_2
  refine ⟨?_, ?_, hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    linarith
  ·
    have := mul_le_mul_of_nonneg_left (show 5 * Real.log 2 ≤ Real.log sc.Y by linarith) quadratic_form_real_part_nonnegativity
    linarith
  ·
    have : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg quadratic_form_real_part_nonnegativity (by linarith)
    linarith
  ·
    exact (pow_le_sc 20 25 (by norm_num)).trans h_inner_product_bound_7
  ·
    rw [house_pow_le_pow_house 10000 (1 / 10) (by norm_num)]
    exact h_log_le_transfer.trans (pow_le_base 50 10000 (by norm_num))
  ·
    have h_indep_family_2 : Real.log sc.T ≤ Real.log (h * sc.T) := by rw [h_log_bound_51]; linarith
    have nonvanishing_log_representation : (c' : ℝ) * Real.log sc.T ≤ sc.n * 1 := by
      have : (c' : ℝ) ≤ 2 * c' + 1 := by linarith [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]
      have := mul_le_mul this h_indep_family_2 h_lt_ne_zero (by positivity)
      linarith
    have h_continuous_3 : sc.T ^ c' ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos h_t_pos_2 _) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
      exact nonvanishing_log_representation
    have he1 : Real.exp 1 ≤ 32 / 5 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (5 : ℝ) ^ sc.n * sc.T ^ c' ≤ 5 ^ sc.n * (32 / 5) ^ sc.n :=
          mul_le_mul_of_nonneg_left (h_continuous_3.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (5 * sc.n) := by rw [← mul_pow, pow_mul]; norm_num
  ·
    have nonvanishing_log_representation : ((2 * c' : ℕ) : ℝ) * Real.log (h * sc.T) ≤ sc.n * 1 := by
      push_cast
      linarith
    have h_continuous_3 : (h * sc.T) ^ (2 * c') ≤ Real.exp 1 ^ sc.n := by
      rw [← Real.log_le_log_iff (pow_pos (mul_pos height_bound_with_discriminant_height_and_lattice_definitions h_t_pos_2) _) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_exp]
      exact nonvanishing_log_representation
    have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    push_cast
    calc (2 : ℝ) ^ (5 * sc.n) * (h * sc.T) ^ (2 * c') ≤ 2 ^ (5 * sc.n) * 4 ^ sc.n :=
          mul_le_mul_of_nonneg_left (h_continuous_3.trans (pow_le_pow_left₀ (Real.exp_pos 1).le he1 _)) (by positivity)
      _ = 2 ^ (7 * sc.n) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          ring
      _ ≤ 2 ^ e := pow_le_pow_right₀ (by norm_num) h7
  ·
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_defect_lower_bound) h_size_bound_4
  ·
    calc Θ ^ 3 * Real.sqrt N ≤ q * q ^ 25 := mul_le_mul (h_theta_bound_8 3 (by norm_num)) h_sqrt_bound_23 h_sqrt_nonneg_11 zero_character_bounded_denominator
      _ = q ^ 26 := by ring
      _ ≤ sc.T := by rw [h_witness_7]; exact pow_le_base 26 100000 (by norm_num)
  ·
    have hD' : D ≤ h * q := h_obtain_mid.trans (mul_le_mul_of_nonneg_left h_theta_le_q height_bound_with_discriminant_height_and_lattice_definitions.le)
    have h_nonneg_product_15 : (N : ℝ) * D ≤ q ^ 50 * (h * q) := mul_le_mul h_log_le_transfer hD' hD0 (pow_nonneg zero_character_bounded_denominator _)
    have numeric_bound : (1 : ℝ) ≤ q ^ 51 := one_le_pow₀ integral_valued_implies_bounded_denominator
    have h_mul_le_22 : 2 * q ^ 51 ≤ q ^ 100000 := by
      calc 2 * q ^ 51 ≤ q * q ^ 51 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg zero_character_bounded_denominator _)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100000 := pow_le_base 52 100000 (by norm_num)
    rw [h_witness_7]
    calc (N : ℝ) * D + h ≤ q ^ 50 * (h * q) + h * q ^ 51 := add_le_add h_nonneg_product_15 (le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions.le numeric_bound)
      _ = h * (2 * q ^ 51) := by ring
      _ ≤ h * q ^ 100000 := mul_le_mul_of_nonneg_left h_mul_le_22 height_bound_with_discriminant_height_and_lattice_definitions.le
  ·
    have ho' : o ≤ (q ^ 50000)⁻¹ := hole.trans (le_of_eq (by rw [Real.rpow_neg valuation_subring_integral, house_pow_le_pow_house 50000 (1 / 2) (by norm_num)]))
    have hA1 : q ^ 25 * (q ^ 50000)⁻¹ ≤ (2 * q)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos pos_power_term _) (by linarith)]
      calc q ^ 25 * (2 * q) = 2 * q ^ 26 := by ring
        _ ≤ q * q ^ 26 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg zero_character_bounded_denominator _)
        _ = q ^ 27 := by ring
        _ ≤ 1 * q ^ 50000 := by rw [one_mul]; exact pow_le_base 27 50000 (by norm_num)
    have hB1 : (q ^ 100000)⁻¹ ≤ (2 * q)⁻¹ := inv_anti₀ (by linarith) (by
      calc 2 * q ≤ q * q := mul_le_mul_of_nonneg_right (by linarith) zero_character_bounded_denominator
        _ = q ^ 2 := by ring
        _ ≤ q ^ 100000 := pow_le_base 2 100000 (by norm_num))
    have hso : Real.sqrt N * o ≤ q ^ 25 * (q ^ 50000)⁻¹ := mul_le_mul h_sqrt_bound_23 ho' h_o_nonneg (pow_nonneg zero_character_bounded_denominator _)
    have h_two_q_le_exp : (2 * q)⁻¹ + (2 * q)⁻¹ = q⁻¹ := by
      rw [← two_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]
    have log_two_le_theta_2 : q⁻¹ ≤ (Θ ^ 10)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) (h_theta_bound_8 10 (by norm_num))
    rw [one_div, h_witness_7]
    linarith
  ·
    linarith
  ·
    exact one_le_mul_of_one_le_of_one_le norm_le_one_2 analytic_approx
  ·
    rw [Fintype.card_sum]
    have h3 : 3 * (q * q ^ 25) ≤ sc.T := by
      rw [h_witness_7]
      calc 3 * (q * q ^ 25) ≤ q * (q * q ^ 25) :=
            mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg zero_character_bounded_denominator (pow_nonneg zero_character_bounded_denominator _))
        _ = q ^ 27 := by ring
        _ ≤ q ^ 100000 := pow_le_base 27 100000 (by norm_num)
    linarith
  ·
    have h_quartic_bound_2 : (N : ℝ) * Θ ^ 4 ≤ q ^ 51 := by
      have := mul_le_mul h_log_le_transfer (h_theta_bound_8 4 (by norm_num)) (pow_nonneg h_cast_nonneg_4 _) (pow_nonneg zero_character_bounded_denominator _)
      calc (N : ℝ) * Θ ^ 4 ≤ q ^ 50 * q := this
        _ = q ^ 51 := by ring
    have h_t_pow_bound_4 : (10 : ℝ) ^ 11 * q ^ 51 ≤ sc.T ^ 2 := by
      rw [h_witness_7]
      calc (10 : ℝ) ^ 11 * q ^ 51 ≤ q * q ^ 51 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) h_q0_lt_q) (pow_nonneg zero_character_bounded_denominator _)
        _ = q ^ 52 := by ring
        _ ≤ (q ^ 100000) ^ 2 := by rw [← pow_mul]; exact pow_le_base _ _ (by norm_num)
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact main_inequality_variants.main_inequality_v1_main_inequality_variants hN1 height_bound_with_discriminant_height_and_lattice_definitions h_obtain_mid h_defect_lower_bound transition_matrix_existence h_cf_mul_theta quadratic_form_real_part_nonnegativity n_le_theta h_sum_nonneg_15 hE product_le_theta hε0 h_epsilon_bound_3 h_cc_nonzero.le eta_le_one hQ h_quartic_bound_2 h_t_pow_bound_4
  ·
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, house_pow_le_pow_house 100 (1 / 1000) (by norm_num)]
    push_cast
    rw [Real.log_pow]
    have h_k_le_card : (Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2) ≤ q :=
      (mul_le_mul (by linarith) product_le_theta h_e_eq_zero h_cast_nonneg_4).trans (by simpa [sq] using h_theta_bound_8 2 (by norm_num))
    have h_cast_left : (N : ℝ) * ((Fintype.card σ : ℝ) * ((e : ℝ) * Real.log 2)) ≤ q ^ 50 * q :=
      mul_le_mul h_log_le_transfer h_k_le_card (mul_nonneg transition_matrix_existence h_e_eq_zero) (pow_nonneg zero_character_bounded_denominator _)
    have h_mul_le_22 : 2 * (q ^ 50 * q) ≤ q ^ 100 := by
      calc 2 * (q ^ 50 * q) ≤ q * (q ^ 50 * q) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg zero_character_bounded_denominator _) zero_character_bounded_denominator)
        _ = q ^ 52 := by ring
        _ ≤ q ^ 100 := pow_le_base 52 100 (by norm_num)
    linarith
  ·
    have g1 : (N : ℝ) * Λ ≤ N * Θ := mul_le_mul_of_nonneg_left h_lambda_le_d valuation_bound_submodule_2
    have g2 : 2 * Θ ^ 10 ≤ Θ * Θ ^ 10 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h_cast_nonneg_4 _)
    have eta2_over_eta3_cubed : Θ ^ 11 ≤ Θ ^ 25 := pow_le_sc 11 25 (by norm_num)
    have analytic_zeta_polynomial_dependence_result : (N : ℝ) ≤ N * Θ := le_mul_of_one_le_right valuation_bound_submodule_2 h_defect_lower_bound
    have integer_null_vector_existence_result : 2 * Θ ≤ Θ ^ 11 := by
      have : Θ ^ 2 ≤ Θ ^ 11 := pow_le_sc 2 11 (by norm_num)
      have := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Θ by linarith) h_cast_nonneg_4
      linarith
    have auxiliary_lie_divisor_coefficient_bound : (N : ℝ) * (2 * Θ) ≤ N * Θ ^ 11 := mul_le_mul_of_nonneg_left integer_null_vector_existence_result valuation_bound_submodule_2
    have main_hypotheses_implication_lie_lattice_entry_bounds : Θ * Θ ^ 10 = Θ ^ 11 := by ring
    linarith
  ·
    rw [Fintype.card_sum]
    have hTi : sc.T⁻¹ ≤ 1 := by simpa using inv_anti₀ one_pos analytic_approx
    have theta_le_theta_pow_thirteen : Θ ≤ Θ ^ 13 := by simpa using pow_le_sc 1 13 (by norm_num)
    have h_split_surjective : Θ ^ 13 ≤ Θ ^ 13 * Real.sqrt N := le_mul_of_one_le_right (pow_nonneg h_cast_nonneg_4 _) h_size_bound_4
    linarith
  ·
    rw [hsum, Fintype.card_sum]
    push_cast
    rw [hA]
    exact main_inequality_variants.main_inequality_v2_main_inequality_variants hN1 height_bound_with_discriminant_height_and_lattice_definitions from_membership (by linarith) hε0 hE h_dichotomy_right hQ h_t
  ·
    rw [Real.rpow_neg valuation_subring_integral, house_pow_le_pow_house 90000 (9 / 10) (by norm_num), one_div, div_eq_mul_inv]
    have h5 : 5 * (q ^ 100000)⁻¹ ≤ (q ^ 90000)⁻¹ := by
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (pow_pos pos_power_term _) (pow_pos pos_power_term _)]
      calc 5 * q ^ 90000 ≤ q * q ^ 90000 := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg zero_character_bounded_denominator _)
        _ = q ^ 90001 := by ring
        _ ≤ 1 * q ^ 100000 := by rw [one_mul]; exact pow_le_base _ _ (by norm_num)
    have hTi : sc.T⁻¹ = (q ^ 100000)⁻¹ := by rw [h_witness_7]
    linarith

end spectral_character_approximation.main_sieve_estimate.diophantine_sieve_existence.extension_existence_and_fiber_construction
