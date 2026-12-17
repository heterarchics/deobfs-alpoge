module
public import Proofs.modular_invariant_axioms

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma hermite_bound_exponential (D : ℕ) (hD : 1 ≤ D) :
    (2 : ℝ) ^ NumberField.hermiteTheorem.rankOfDiscrBdd D ≤ 2 + 9 / 4 * D := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set n := Nat.floor (Real.log ((9 / 4 : ℝ) * D) / Real.log (3 * π / 4)) with hn
  have h_log_pos : 0 ≤ Real.log ((9 / 4 : ℝ) * D) := Real.log_nonneg (by linarith)
  have h2 : Real.log 2 ≤ Real.log (3 * π / 4) :=
    Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])
  have linear_le_tower : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn2 : (2 : ℝ) ^ n ≤ 9 / 4 * D := by
    have hq : 0 ≤ Real.log ((9 / 4 : ℝ) * D) / Real.log (3 * π / 4) :=
      div_nonneg h_log_pos (by linarith)
    have h1 : (n : ℝ) ≤ Real.log ((9 / 4 : ℝ) * D) / Real.log 2 :=
      (Nat.floor_le hq).trans (div_le_div_of_nonneg_left h_log_pos linear_le_tower h2)
    have h3 : Real.log ((2 : ℝ) ^ n) ≤ Real.log ((9 / 4 : ℝ) * D) := by
      rw [Real.log_pow]
      exact (le_div_iff₀ linear_le_tower).mp h1
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp h3
  show (2 : ℝ) ^ max 1 n ≤ 2 + 9 / 4 * D
  rcases le_total 1 n with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h, pow_one]
    have : (0 : ℝ) ≤ D := by positivity
    linarith

private lemma hermite_bound_sqrt_lower_upper_bound (D : ℕ) (E : ℝ) (hE : 1 ≤ E) (hDE : (D : ℝ) ≤ E) :
    1 ≤ hermite_bound_sqrt D ∧ hermite_bound_sqrt D ≤ 7 * E ^ 2 := by
  set b : ℝ := (NumberField.hermiteTheorem.boundOfDiscBdd D : ℝ) with hb
  have hb' : b = Real.sqrt D * 2 ^ NumberField.hermiteTheorem.rankOfDiscrBdd D + 1 := by
    simp [hb, NumberField.hermiteTheorem.boundOfDiscBdd]
  have corollary_Q : 0 ≤ b := by rw [hb']; positivity
  have implies_euclidean_plane : 1 ≤ E ^ 2 := one_le_pow₀ hE
  have h_deform_prop : b ≤ 6 * E ^ 2 := by
    rcases Nat.eq_zero_or_pos D with h0 | hpos
    · rw [hb', h0, Nat.cast_zero, Real.sqrt_zero, zero_mul, zero_add]
      linarith
    · have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hpos
      have hr := hermite_bound_exponential            D hpos
      have hsq : Real.sqrt D ≤ D := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      have h0 : (0 : ℝ) ≤ 2 ^ NumberField.hermiteTheorem.rankOfDiscrBdd D := by positivity
      rw [hb']
      calc Real.sqrt D * 2 ^ NumberField.hermiteTheorem.rankOfDiscrBdd D + 1
          ≤ D * (2 + 9 / 4 * D) + 1 := by gcongr
        _ ≤ 6 * (D : ℝ) ^ 2 := by nlinarith
        _ ≤ 6 * E ^ 2 := by gcongr
  refine ⟨?_, ?_⟩
  · unfold hermite_bound_sqrt
    rw [← hb]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  · unfold hermite_bound_sqrt
    rw [← hb]
    calc Real.sqrt (1 + b ^ 2) ≤ 1 + b := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
      _ ≤ 7 * E ^ 2 := by linarith

private lemma log_144_le_8 : Real.log 144 ≤ 8 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have z_sub_x_ne_zero : Real.exp 8 = Real.exp 1 ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [z_sub_x_ne_zero]
  have := pow_le_pow_left₀ (by norm_num) h2 8
  linarith [show (144 : ℝ) ≤ 2 ^ 8 by norm_num]
theorem non_cm_effective_bound_estimate (d D d' D' : ℕ) (h : ℝ) (hd : 1 ≤ d) (hD : 1 ≤ D)
    (hd' : 1 ≤ d') (iterated_deriv_eq : d' ≤ 4 * d) (h_d_mul_d_inv : (D' : ℝ) ≤ (D : ℝ) ^ 4 * 144 ^ d) (hh : 0 ≤ h) :
    (bound_exponential d' (8 * d' * (h + 9) + d' ^ 2 * Real.log (2 * hermite_bound_sqrt D'))
      (hermite_bound_sqrt D') : ℝ) ≤ non_cm_effective_bound d D h := by
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have inductive_hypothesis : (1 : ℝ) ≤ d' := by exact_mod_cast hd'
  have h_d_prime_bound : (d' : ℝ) ≤ 4 * d := by exact_mod_cast iterated_deriv_eq
  have h_pow_bound_6 : (1 : ℝ) ≤ 144 ^ (2 * d) := one_le_pow₀ (by norm_num)
  set E : ℝ := (D : ℝ) ^ 4 * 144 ^ d with hE
  have fourier_parity : 1 ≤ E := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ (by norm_num))
  have implies_euclidean_plane : E ^ 2 = (144 : ℝ) ^ (2 * d) * (D : ℝ) ^ 8 := by
    rw [hE, mul_pow, ← pow_mul, ← pow_mul, mul_comm d 2]; ring
  obtain ⟨hB1, h_p_adic_completion⟩ := hermite_bound_sqrt_lower_upper_bound D' E fourier_parity h_d_mul_d_inv
  generalize hermite_bound_sqrt D' = B at hB1 h_p_adic_completion ⊢
  set a : ℝ := h + 1 with ha
  have imaginary_part_inequality : 1 ≤ a := by linarith
  have h_log_nonneg_14 : 0 ≤ Real.log (2 * B) := Real.log_nonneg (by linarith)
  have log_b_nonneg : Real.log (2 * B) ≤ 26 * ((d : ℝ) * D) := by
    have h2B : 2 * B ≤ (144 : ℝ) ^ (2 * d + 1) * (D : ℝ) ^ 8 := by
      have e : (144 : ℝ) ^ (2 * d + 1) * (D : ℝ) ^ 8 = 144 * E ^ 2 := by rw [implies_euclidean_plane, pow_succ]; ring
      have : (0 : ℝ) ≤ E ^ 2 := by positivity
      linarith
    have h_analytic_4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < D by linarith)
    have h1 := mul_le_mul_of_nonneg_left log_144_le_8 (show (0 : ℝ) ≤ 2 * d + 1 by positivity)
    calc Real.log (2 * B) ≤ Real.log ((144 : ℝ) ^ (2 * d + 1) * (D : ℝ) ^ 8) :=
          Real.log_le_log (by linarith) h2B
      _ = (2 * d + 1) * Real.log 144 + 8 * Real.log D := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast; ring
      _ ≤ 26 * ((d : ℝ) * D) := by
          have p1 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right (by positivity) hD1
          have p2 : (D : ℝ) ≤ d * D := le_mul_of_one_le_left (by positivity) moller_column_decomposition
          linarith
  set S : ℝ := 8 * d' * (h + 9) + d' ^ 2 * Real.log (2 * B) with hS
  have hS0 : 0 ≤ S := by positivity
  have h_finrank_pos_2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ moller_column_decomposition) hD1
  have h_s_le_bound : S ≤ 704 * ((d : ℝ) ^ 3 * D * a) := by
    have e1 : 8 * (d' : ℝ) * (h + 9) ≤ 288 * ((d : ℝ) * a) := by
      have := mul_le_mul h_d_prime_bound (show h + 9 ≤ 9 * a by linarith) (by positivity) (by positivity)
      linarith
    have e2 : (d : ℝ) * a ≤ (d : ℝ) ^ 3 * D * a := by
      have : (d : ℝ) * 1 ≤ (d : ℝ) * ((d : ℝ) ^ 2 * D) := mul_le_mul_of_nonneg_left h_finrank_pos_2 (by positivity)
      have := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ a by linarith)
      linarith
    have eval_rename_sum_inr_eq_aeval_map : (d' : ℝ) ^ 2 ≤ 16 * (d : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_d_prime_bound 2
      linarith
    have bounded_rational_projection_with_lifting_main_implication_chains : (d' : ℝ) ^ 2 * Real.log (2 * B) ≤ 16 * (d : ℝ) ^ 2 * (26 * ((d : ℝ) * D)) :=
      mul_le_mul eval_rename_sum_inr_eq_aeval_map log_b_nonneg h_log_nonneg_14 (by positivity)
    have main_implication_chain_main_implication_chains_2 : (d : ℝ) ^ 3 * D ≤ (d : ℝ) ^ 3 * D * a := le_mul_of_one_le_right (by positivity) imaginary_part_inequality
    linarith
  set Q : ℝ := (d : ℝ) ^ 7 * 144 ^ (2 * d) * (D : ℝ) ^ 8 * a ^ 2 with hQ
  have h_bounded_dep_13 : (1 : ℝ) ≤ (d : ℝ) ^ 7 := one_le_pow₀ moller_column_decomposition
  have h_d8_ge_one : (1 : ℝ) ≤ (D : ℝ) ^ 8 := one_le_pow₀ hD1
  have main_implication_one_holds_number_theoretic_transfer : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ imaginary_part_inequality
  have h_q_plus_one_bound : 1 ≤ Q := by
    have := one_le_mul_of_one_le_of_one_le h_bounded_dep_13 h_pow_bound_6
    have := one_le_mul_of_one_le_of_one_le this h_d8_ge_one
    exact one_le_mul_of_one_le_of_one_le this main_implication_one_holds_number_theoretic_transfer
  have hS2 : 1000 * (d' : ℝ) * S ^ 2 ≤ 2 * 10 ^ 9 * Q := by
    have f1 : S ^ 2 ≤ (704 * ((d : ℝ) ^ 3 * D * a)) ^ 2 := pow_le_pow_left₀ hS0 h_s_le_bound 2
    have f2 : 1000 * (d' : ℝ) * S ^ 2 ≤ 4000 * (d : ℝ) * (704 * ((d : ℝ) ^ 3 * D * a)) ^ 2 :=
      mul_le_mul (by linarith) f1 (by positivity) (by positivity)
    have parametric_hypotheses_imply_cardinality_bound : (D : ℝ) ^ 2 ≤ 144 ^ (2 * d) * (D : ℝ) ^ 8 := by
      have : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 8 := pow_le_pow_right₀ hD1 (by norm_num)
      have := mul_le_mul_of_nonneg_right h_pow_bound_6 (show (0 : ℝ) ≤ (D : ℝ) ^ 8 by positivity)
      linarith
    have pair_four_eq_and : (d : ℝ) ^ 7 * a ^ 2 * (D : ℝ) ^ 2 ≤ (d : ℝ) ^ 7 * a ^ 2 * (144 ^ (2 * d) * (D : ℝ) ^ 8) :=
      mul_le_mul_of_nonneg_left parametric_hypotheses_imply_cardinality_bound (by positivity)
    have pair_five_eq_ex : 4000 * (d : ℝ) * (704 * ((d : ℝ) ^ 3 * D * a)) ^ 2 =
        1982464000 * ((d : ℝ) ^ 7 * a ^ 2 * (D : ℝ) ^ 2) := by ring
    have G_property_6 : Q = (d : ℝ) ^ 7 * a ^ 2 * (144 ^ (2 * d) * (D : ℝ) ^ 8) := by rw [hQ]; ring
    linarith
  have h_common_denom_4 : 2 * B + 1 ≤ 15 * Q := by
    have g1 : (144 : ℝ) ^ (2 * d) * (D : ℝ) ^ 8 ≤ Q := by
      have : (1 : ℝ) ≤ (d : ℝ) ^ 7 * a ^ 2 := one_le_mul_of_one_le_of_one_le h_bounded_dep_13 main_implication_one_holds_number_theoretic_transfer
      have e : Q = (d : ℝ) ^ 7 * a ^ 2 * (144 ^ (2 * d) * (D : ℝ) ^ 8) := by rw [hQ]; ring
      rw [e]
      exact le_mul_of_one_le_left (by positivity) this
    have : E ^ 2 ≤ Q := implies_euclidean_plane ▸ g1
    linarith
  have hy0 : 0 ≤ 1000 * (d' : ℝ) * S ^ 2 + 2 * B := by positivity
  have hc := Nat.ceil_lt_add_one hy0
  set Y : ℝ := 10 ^ 12 * (d : ℝ) ^ 7 * 2 ^ d * 144 ^ (2 * d) * (D : ℝ) ^ 8 * (h + 1) ^ 2 with hY
  have h_y_eq : Y = 10 ^ 12 * 2 ^ d * Q := by rw [hY, hQ, ha]; ring
  have h_derivation_kernel : (1 : ℝ) ≤ 2 ^ d := one_le_pow₀ (by norm_num)
  have h_commute_5 : 10 ^ 12 * Q ≤ Y := by
    rw [h_y_eq]
    have := mul_le_mul_of_nonneg_right h_derivation_kernel (show (0 : ℝ) ≤ 10 ^ 12 * Q by positivity)
    linarith
  have h_r_bound_le_qy : 1 ≤ Y := by linarith
  have hbase : (3 * (⌈1000 * (d' : ℝ) * S ^ 2 + 2 * B⌉₊ : ℝ)) ≤ Y := by
    linarith
  unfold bound_exponential non_cm_effective_bound
  rw [← hY]
  push_cast
  calc (3 * (⌈1000 * (d' : ℝ) * S ^ 2 + 2 * B⌉₊ : ℝ)) ^ d' ≤ Y ^ d' :=
        pow_le_pow_left₀ (by positivity) hbase d'
    _ ≤ Y ^ (4 * d) := pow_le_pow_right₀ h_r_bound_le_qy iterated_deriv_eq

end valuation_height_bounds_4
