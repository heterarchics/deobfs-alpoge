module
public import Mathlib

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation

theorem existence_of_exponential_approximation_field_galois_approximation (c c' : ℕ) {u T : ℝ} (hu : 200 ≤ u) (hT : 50 * u ^ (c' + 1) ≤ T) {q₀ : ℕ}
    (hq : u ^ (c + c' + 4) ≤ q₀) :
    ∃ (η : ℝ) (Lp K : ℕ), 0 < η ∧ η ≤ 1 / 50 ∧ η ≤ (u ^ c')⁻¹ ∧ η ≤ u⁻¹ ∧ T⁻¹ ≤ η ∧
      q₀ * (1 - 6 / u) ≤ Real.exp (Lp * η) ∧ Real.exp (Lp * η) ≤ q₀ * (1 - 4 / u) ∧
      Real.exp (Lp * η) ≤ q₀ * (1 - 1 / T) ∧ Real.log q₀ ≤ Lp * η + 7 / u ∧
      u ^ c' ≤ Real.exp (Lp * η) ∧ 2 ≤ Real.exp (Lp * η) ∧ K ≤ 2 * Lp ∧
      4 * u ^ (c + 2) * Real.exp (Lp * η) ≤ Real.exp (K * η) ∧
      Real.exp (K * η) ≤ 8 * u ^ (c + 2) * q₀ ∧ (K : ℝ) ≤ 100 * u ^ (c' + 1) * Real.log q₀ := by
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have power_in_span_2 : ∀ n : ℕ, 1 ≤ u ^ n := fun n => one_le_pow₀ hu1
  have u_pos : ∀ n : ℕ, 0 < u ^ n := fun n => pow_pos hu0 n
  have hui : 0 < u⁻¹ := inv_pos.2 hu0
  have inv_u_le_half : u⁻¹ ≤ 1 / 200 := by
    rw [show (1 : ℝ) / 200 = (200 : ℝ)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) hu
  have inv_four_u_le_inv_four : 4 / u = 4 * u⁻¹ := by ring
  have cayley_continuity_witness : 6 / u = 6 * u⁻¹ := by ring
  have h_div_eq_mul_inv : 7 / u = 7 * u⁻¹ := by ring
  set P : ℝ := u ^ (c' + 1) with hP
  have hP0 : 0 < P := u_pos (c' + 1)
  set η : ℝ := (50 * P)⁻¹ with hη
  have hP1 : u ^ c' ≤ P := pow_le_pow_right₀ hu1 (Nat.le_succ c')
  have hP2 : u ≤ P := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ P := pow_le_pow_right₀ hu1 (by omega)
  have h_cc_nonzero : 0 < η := inv_pos.2 (by linarith)
  have h_eta_le : η ≤ 1 / 50 := by
    rw [hη, show (1 : ℝ) / 50 = (50 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [power_in_span_2 (c' + 1)])
  have h_cross_result : η ≤ (u ^ c')⁻¹ := by
    rw [hη]; exact inv_anti₀ (u_pos c') (by linarith)
  have h_ball_subset : η ≤ u⁻¹ := by
    rw [hη]; exact inv_anti₀ hu0 (by linarith)
  have t_pow_eta_ge_one : T⁻¹ ≤ η := by
    rw [hη]; exact inv_anti₀ (by linarith) hT
  have h_upper_tail_sup : η⁻¹ = 50 * P := by rw [hη, inv_inv]
  have q_le_u : u ^ (c + 3) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have u_is_unit : u ^ (c' + 1) ≤ (q₀ : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by omega)) hq
  have zero_character_bounded_denominator : (0 : ℝ) < q₀ := lt_of_lt_of_le (u_pos _) hq
  set s : ℝ := 1 - 4 / u with hs
  have hs1 : s ≤ 1 := by rw [hs, inv_four_u_le_inv_four]; linarith
  have pfaffian_as_determinant_of_submatrix : 1 / 2 ≤ s := by rw [hs, inv_four_u_le_inv_four]; linarith
  have hs0 : 0 < s := by linarith
  have h_st_nonzero : 0 < (q₀ : ℝ) * s := mul_pos zero_character_bounded_denominator hs0
  have q0_half_le_mul : (q₀ : ℝ) / 2 ≤ q₀ * s := by
    have := mul_le_mul_of_nonneg_left pfaffian_as_determinant_of_submatrix zero_character_bounded_denominator.le
    linarith
  set v : ℝ := Real.log (q₀ * s) with boolean_component_weight
  have cons_le_sum_pairs : 0 ≤ v := Real.log_nonneg (by linarith [power_in_span_2 (c' + 1)])
  have h_exp_eq_3 : Real.exp v = q₀ * s := Real.exp_log h_st_nonzero
  have h_val_pos : v ≤ Real.log q₀ := by
    rw [boolean_component_weight, Real.log_mul zero_character_bounded_denominator.ne' hs0.ne']; linarith [Real.log_nonpos hs0.le hs1]
  set Lp : ℕ := ⌊v / η⌋₊ with hL
  have l_pos : (Lp : ℝ) ≤ v / η := Nat.floor_le (div_nonneg cons_le_sum_pairs h_cc_nonzero.le)
  have complexification_tensor_lift_2 : (Lp : ℝ) * η ≤ v := (le_div_iff₀ h_cc_nonzero).1 l_pos
  have hL2 : v < ((Lp : ℝ) + 1) * η := (div_lt_iff₀ h_cc_nonzero).1 (Nat.lt_floor_add_one _)
  have h_log_height_eq : v < (Lp : ℝ) * η + η := by rw [add_mul, one_mul] at hL2; exact hL2
  have bound_monotone_exponent : Real.exp (Lp * η) ≤ q₀ * s := by rw [← h_exp_eq_3]; exact Real.exp_le_exp.2 complexification_tensor_lift_2
  have diag_conjugator_low_eigenvalue : (q₀ : ℝ) * (1 - 6 / u) ≤ Real.exp (Lp * η) := by
    have h1 : Real.exp (v + -η) ≤ Real.exp (Lp * η) := Real.exp_le_exp.2 (by linarith)
    have h2 : 1 - η ≤ Real.exp (-η) := by have := Real.add_one_le_exp (-η); linarith
    rw [Real.exp_add, h_exp_eq_3] at h1
    have hs' : s = 1 - 4 * u⁻¹ := by rw [hs, inv_four_u_le_inv_four]
    have h3 : 1 - 6 / u ≤ s * (1 - η) := by
      rw [mul_sub, mul_one, cayley_continuity_witness]; linarith [mul_le_of_le_one_left h_cc_nonzero.le hs1]
    have h4 : (q₀ : ℝ) * (s * (1 - η)) ≤ q₀ * s * Real.exp (-η) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left h2 h_st_nonzero.le
    calc (q₀ : ℝ) * (1 - 6 / u) ≤ q₀ * (s * (1 - η)) := mul_le_mul_of_nonneg_left h3 zero_character_bounded_denominator.le
      _ ≤ _ := h4
      _ ≤ _ := h1
  have half_r_s_eq : (q₀ : ℝ) / 2 ≤ Real.exp (Lp * η) := by
    have h1 : (1 : ℝ) / 2 ≤ 1 - 6 / u := by rw [cayley_continuity_witness]; linarith
    have := mul_le_mul_of_nonneg_left h1 zero_character_bounded_denominator.le
    linarith
  set w : ℝ := Real.log (4 * u ^ (c + 2)) with hw
  have h_one_le_pow_17 : 1 ≤ 4 * u ^ (c + 2) := by linarith [power_in_span_2 (c + 2)]
  have hw0 : 0 ≤ w := Real.log_nonneg h_one_le_pow_17
  have exp_eq_pow : Real.exp w = 4 * u ^ (c + 2) := Real.exp_log (by linarith)
  set J : ℕ := ⌈w / η⌉₊ with left_kernel_of_one_minus_eps
  have hJ1 : w ≤ (J : ℝ) * η := (div_le_iff₀ h_cc_nonzero).1 (Nat.le_ceil _)
  have hJ2 : (J : ℝ) * η < w + η := by
    have := Nat.ceil_lt_add_one (div_nonneg hw0 h_cc_nonzero.le)
    rw [← left_kernel_of_one_minus_eps] at this
    have h := mul_lt_mul_of_pos_right this h_cc_nonzero
    rw [add_mul, div_mul_cancel₀ _ h_cc_nonzero.ne', one_mul] at h
    exact h
  set K : ℕ := Lp + J with hK
  have k_eta_bound : (K : ℝ) * η = Lp * η + J * η := by rw [hK]; push_cast; ring
  have hwv : w + 2 * η ≤ v := by
    have linear_le_tower : 2 * η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have z_sub_x_ne_zero : 4 * u ^ (c + 2) * 2 ≤ q₀ * s := by
      have h4 : u ^ (c + 3) = u ^ (c + 2) * u := pow_succ u (c + 2)
      have h5 := mul_le_mul_of_nonneg_left (show (16 : ℝ) ≤ u by linarith) (u_pos (c + 2)).le
      linarith
    have log_eight_eq : Real.log (4 * u ^ (c + 2) * 2) ≤ v :=
      Real.log_le_log (by linarith [u_pos (c + 2)]) z_sub_x_ne_zero
    rw [Real.log_mul (by linarith [u_pos (c + 2)] : (0 : ℝ) < 4 * u ^ (c + 2)).ne' (by norm_num)] at log_eight_eq
    rw [hw]; linarith
  have h_mul_le_succ : J ≤ Lp := by
    have h1 : (J : ℝ) * η < (Lp : ℝ) * η := by linarith
    have h2 : (J : ℝ) < Lp := lt_of_mul_lt_mul_right h1 h_cc_nonzero.le
    exact_mod_cast h2.le
  refine ⟨η, Lp, K, h_cc_nonzero, h_eta_le, h_cross_result, h_ball_subset, t_pow_eta_ge_one, diag_conjugator_low_eigenvalue, bound_monotone_exponent, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  ·
    have : s ≤ 1 - 1 / T := by rw [hs, inv_four_u_le_inv_four, one_div]; linarith
    exact le_trans bound_monotone_exponent (mul_le_mul_of_nonneg_left this zero_character_bounded_denominator.le)
  ·
    set r : ℝ := 1 - 6 / u with hr
    have hr0 : 0 < r := by rw [hr, cayley_continuity_witness]; linarith
    have hlr : Real.log (q₀ * r) ≤ Lp * η := by
      have := Real.log_le_log (mul_pos zero_character_bounded_denominator hr0) diag_conjugator_low_eigenvalue
      rwa [Real.log_exp] at this
    rw [Real.log_mul zero_character_bounded_denominator.ne' hr0.ne'] at hlr
    have hinv : r⁻¹ ≤ 1 + 7 * u⁻¹ := by
      have hmul : 1 ≤ r * (1 + 7 * u⁻¹) := by
        have e : (1 - 6 * u⁻¹) * (1 + 7 * u⁻¹) = 1 + u⁻¹ - 42 * (u⁻¹ * u⁻¹) := by ring
        have := mul_le_mul_of_nonneg_left inv_u_le_half hui.le
        rw [hr, cayley_continuity_witness, e]; linarith
      calc r⁻¹ ≤ r⁻¹ * (r * (1 + 7 * u⁻¹)) := le_mul_of_one_le_right (inv_nonneg.2 hr0.le) hmul
        _ = 1 + 7 * u⁻¹ := by field_simp
    have := Real.one_sub_inv_le_log_of_pos hr0
    rw [h_div_eq_mul_inv]; linarith
  ·
    have h4 : u ^ (c' + 1) = u ^ c' * u := pow_succ u c'
    have h5 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ u by linarith) (u_pos c').le
    linarith
  · linarith
  · have h1 : Real.exp (Lp * η + w) ≤ Real.exp (K * η) := Real.exp_le_exp.2 (by rw [k_eta_bound]; linarith)
    rw [Real.exp_add, exp_eq_pow] at h1
    linarith
  · have h1 : Real.exp (K * η) ≤ Real.exp (v + w + η) := Real.exp_le_exp.2 (by rw [k_eta_bound]; linarith)
    rw [Real.exp_add, Real.exp_add, h_exp_eq_3, exp_eq_pow] at h1
    have he : Real.exp η ≤ 2 := by
      have h2 : η ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      calc Real.exp η ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 h2
        _ = 2 := Real.exp_log (by norm_num)
    have qs_in_ball : (q₀ : ℝ) * s ≤ q₀ := mul_le_of_le_one_right zero_character_bounded_denominator.le hs1
    calc Real.exp (K * η) ≤ q₀ * s * (4 * u ^ (c + 2)) * Real.exp η := h1
      _ ≤ q₀ * (4 * u ^ (c + 2)) * 2 := by gcongr
      _ = 8 * u ^ (c + 2) * q₀ := by ring
  ·
    have hK2 : (K : ℝ) ≤ 2 * Lp := by exact_mod_cast (show K ≤ 2 * Lp by omega)
    have h_fderiv_dot : (Lp : ℝ) ≤ 50 * P * v := by rw [div_eq_mul_inv, h_upper_tail_sup] at l_pos; linarith
    have := mul_le_mul_of_nonneg_left h_val_pos (by linarith : (0 : ℝ) ≤ 100 * P)
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
