module
public import Proofs.field_sieve_main_hypothesis
public import Proofs.galois_field_sieve
public import Proofs.taylor_companion_bound_2
public import Proofs.monotone_partition_sequence
public import Proofs.galois_approximation_bounds_2

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve.Field additive_combinatorics_sieve.CoefficientData

namespace monotone_partition_decomposition

private theorem monotone_partition_existence {g : Parameters} {L : ℕ} (t : flat_sequence g L) {n' : ℕ} (hn : t.n ≤ n') :
    ∃ p : ℕ → ℝ, Monotone p ∧ (∀ d, g.β ≤ p d) ∧ (∀ d, p d ≤ g.beta_times_exponential L) ∧
      t.truncated_indicator_sum L = ∑ d ∈ Finset.range n', extract_fin_option (d + 1) (Set.Ioc (p d) (p (d + 1))) := by
  by_cases hL : L ≤ g.K
  · obtain ⟨p, hmono, hβ, hi, -, hsum⟩ := t.monotone_partition_measure_decomposition hn hL
    refine ⟨p, hmono, hβ, fun d => ?_, hsum⟩
    obtain ⟨i, ik_le_jk_plus_lk, hpi⟩ := hi d
    rw [hpi, Parameters.beta_times_exponential, Parameters.exponential_eta]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast ik_le_jk_plus_lk) g.h_eta_pos_3.le)) g.beta_pos_x.le
  · push_neg at hL
    have h0 : t.amf_construction 0 = 0 := by rw [← t.flat g.K hL]; exact t.zero g.K le_rfl
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, t.amf_construction i = 0 := fun i => Nat.le_zero.mp (h0 ▸ t.anti (Nat.zero_le i))
    let t0 : flat_sequence g 0 :=
      ⟨fun _ => 0, fun _ _ _ => le_rfl, fun i hi => absurd hi (Nat.not_lt_zero i), fun _ _ => rfl⟩
    obtain ⟨p, hmono, hβ, hi, -, hsum⟩ :=
      t0.monotone_partition_measure_decomposition (n' := n') (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨p, hmono, hβ, fun d => ?_, ?_⟩
    · obtain ⟨i, kernel_preservation_bounded_height_polynomials_and_eigenform_existence, hpi⟩ := hi d
      have h_not_in_ideal : i = 0 := by omega
      subst h_not_in_ideal
      rw [hpi, Parameters.beta_times_exponential, Parameters.exponential_eta]
      simp only [CharP.cast_eq_zero, zero_mul, Real.exp_zero, mul_one]
      exact le_mul_of_one_le_right g.beta_pos_x.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) g.h_eta_pos_3.le))
    · rw [← hsum]
      funext m μ
      simp [flat_sequence.truncated_indicator_sum, flat_sequence.min_remainder, house_zero_eq_zero_house_function_and_theta_polynomials]

end monotone_partition_decomposition

theorem main_galois_inequality (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hW : prime_detection_prop L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (ω : prime_weight_structure) (β : L ≃ₐ[ℚ] L) (g : Parameters) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (t : flat_sequence g Lp),
      w.main_hypothesis_bundle_field_sieve_construction κ ω g Lp m h k Y ℓ S G wd → t.n ≤ 2 * m → sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd (2 * m) q →
      w.compatibility_condition_extension_data_boundedness ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) => t.truncated_indicator_sum Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹ := by
  obtain ⟨c, hc⟩ := additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_of_constant L hW
  refine ⟨c + 31, by omega, ?_⟩
  intro w ω β g Lp m h k Y q inst ℓ S G wd t hR alternative_bound_from_bundle_holds hB
  obtain ⟨p, hmono, h_integral_point, hpj, hsum⟩ := monotone_partition_decomposition.monotone_partition_existence t alternative_bound_from_bundle_holds
  have h_card_bound_13 : c ≤ c + 31 := by omega
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.1.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hmN : 1 ≤ m := by exact_mod_cast hm1
  have hS1 : (1 : ℝ) ≤ S := le_trans (by norm_num) hR.1.main_hypothesis_implies_ultrafilter_growth.1
  have h_mem_filter_5 : (m : ℝ) ^ (40 * (c + 31)) ≤ S := hR.1.s_lower_bound_2
  have nonneg_l : (0 : ℝ) ≤ ℓ := le_trans (by norm_num) hR.1.ell_lower_bound_2
  have h_p_adic_exp : ℓ ≤ m := by
    have h_n0_lower : (1 : ℝ) ≤ 200 * ℓ := by linarith [hR.1.ell_lower_bound_2]
    calc ℓ ≤ 200 * ℓ := by linarith
      _ ≤ (200 * ℓ) ^ (c + 31) := le_self_pow₀ h_n0_lower (by omega)
      _ ≤ m := hR.1.power_bound_3
  have hpr : 1 ≤ g.exponential_eta Lp := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg Lp) g.h_eta_pos_3.le)
  have hX1 : 1 ≤ S * g.exponential_eta Lp := one_le_mul_of_one_le_of_one_le hS1 hpr
  have h_outside_eq_one : S ^ (c + 31) ≤ g.β :=
    le_trans (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _) hR.1.eta_power_le_beta
  have one_le_exp_beta : 1 ≤ g.β := le_trans (one_le_pow₀ hS1) h_outside_eq_one
  have h_beta_eq : g.β ≤ g.beta_times_exponential Lp := le_mul_of_one_le_right (by linarith) hpr
  have h_beta_bound : ∀ e ≤ 40 * (c + 31) + 2, g.beta_times_exponential Lp * (m : ℝ) ^ e ≤ wd := fun e he =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm1 he) (by linarith)) hR.1.h_eta_bound_5
  have beta_exp_bound : g.beta_times_exponential Lp ≤ wd := by simpa using h_beta_bound 0 (Nat.zero_le _)
  have h_w_c_inv_g : 1 ≤ wd := by linarith
  have exponential_inverse_for_level_two : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
  have h_wd_lower_bound : wd ≤ 4 * ((m : ℝ) ^ 2 * wd) := by nlinarith
  have hA1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by nlinarith
  have h_37 : ∀ d, p d * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := fun d =>
    mul_le_mul_of_nonneg_right ((hpj d).trans (beta_exp_bound.trans h_wd_lower_bound)) (by linarith)
  have hp0 : ∀ d, 0 ≤ p d := fun d => by linarith [h_integral_point d]
  have pow_ineq : ∀ d, (p d * S) ^ c ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := fun d =>
    (pow_le_pow_left₀ (mul_nonneg (hp0 d) (by linarith)) (h_37 d) c).trans (pow_le_pow_right₀ hA1 h_card_bound_13)
  obtain ⟨P0, hP0⟩ : ω.S.Nonempty := by
    by_contra kernel_nonzero
    rw [Finset.not_nonempty_iff_eq_empty] at kernel_nonzero
    have h1 := ω.gaussian_sum_one_dim_bound
    rw [kernel_nonzero, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h_p0_pos : (0 : ℝ) < (P0 : ℕ) := by exact_mod_cast P0.2.pos
  have evals_vanish : (Y : ℝ) ≤ (P0 : ℕ) := by exact_mod_cast (hR.1.thin P0 hP0).1.le
  have h_r_bound_le_qy : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ hA1) hR.1.h_sieve_bound
  have zero_character_bounded_denominator : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have m_ge_three : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 40 := pow_le_pow_right₀ hm1 (by norm_num)
  have h_log_inverse_eq : Real.log q ≤ (m : ℝ) ^ 3 := by
    have height_bound_9 : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ nonneg_l h_p_adic_exp 2
    calc Real.log q ≤ m * ℓ ^ 2 := hB.2
      _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left height_bound_9 (by linarith)
      _ = (m : ℝ) ^ 3 := by ring
  have cubic_lower_bound_2 : (m : ℝ) ^ 3 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_mem_filter_5
  have h_scaled_bound_8 : 4 * S ^ 20 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) := by
    have s_pow_20_pos : (0 : ℝ) ≤ S ^ 20 := by positivity
    have h4 : 4 * S ^ 20 ≤ (4 * S) ^ 20 := by rw [mul_pow]; nlinarith
    have hmw : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le exponential_inverse_for_level_two h_w_c_inv_g
    have four_s_le_four_m_sq : 4 * S ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
      calc 4 * S = 4 * 1 * S := by ring
        _ ≤ 4 * ((m : ℝ) ^ 2 * wd) * S :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmw (by norm_num)) (by linarith)
    exact h4.trans ((pow_le_pow_left₀ (by linarith) four_s_le_four_m_sq 20).trans (pow_le_pow_right₀ hA1 (by omega)))
  have h_sum_bound_10 : ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c ≤
      g.beta_times_exponential Lp * (m : ℝ) ^ (40 * c + 2) := by
    have module_hom : (2 : ℝ) * m ≤ (m : ℝ) ^ 2 := by nlinarith
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ ∑ _d ∈ Finset.range (2 * m), g.beta_times_exponential Lp * (m : ℝ) ^ (40 * c) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_right (hpj _) (by positivity)
      _ = g.beta_times_exponential Lp * ((2 * (m : ℝ)) * (m : ℝ) ^ (40 * c)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ g.beta_times_exponential Lp * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * c)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right module_hom (by positivity)) (by linarith)
      _ = g.beta_times_exponential Lp * (m : ℝ) ^ (40 * c + 2) := by ring
  rw [hsum]
  refine additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve.compatibility_condition_extension_data_boundedness.monotone_bounds_field_galois_approximation_3 (hc w ω β S G ((m : ℝ) ^ 40) Y (2 * m) q p hR.main_hypothesis_implies_ultrafilter_growth ?_ ?_ ?_ ?_ ?_ (by omega) ?_
    ?_ (fun d _ => hmono (Nat.le_succ d)) ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_
  ·
    exact hR.2.2.trans (h_p_adic_exp.trans (le_self_pow₀ hm1 (by norm_num)))
  ·
    exact le_trans (by norm_num) (le_trans hm (le_self_pow₀ hm1 (by norm_num)))
  ·
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ hm1 (by omega)) h_mem_filter_5
  ·
    exact main_construction_data_additive_combinatorics_sieve.field_approximation_condition_field_sieve_construction.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 h_card_bound_13)) hR.2.1
  ·
    have fin_succ_lt : Real.log (2 * Y) ≤ 2 * m := by
      have hl : Real.log (2 * Y) ≤ Real.log (2 * (P0 : ℕ)) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) h_p0_pos.ne'] at hl
      have := Real.log_two_lt_d9
      linarith [hR.1.h_log_bound_17 P0 hP0]
    push_cast
    calc 2 * (m : ℝ) * Real.log (2 * Y) ≤ 2 * m * (2 * m) :=
          mul_le_mul_of_nonneg_left fin_succ_lt (by linarith)
      _ ≤ (m : ℝ) ^ 3 := by nlinarith
      _ ≤ (m : ℝ) ^ 40 := m_ge_three
  ·
    push_cast
    have : (m : ℝ) ^ 2 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_mem_filter_5
    nlinarith
  ·
    exact one_le_exp_beta.trans (h_integral_point 0)
  ·
    intro d _
    have hpd : 0 < p d := by linarith [h_integral_point d]
    have log_height_rational_bound : S * p (d + 1) / p d ≤ S * g.exponential_eta Lp := by
      rw [div_le_iff₀ hpd]
      have h1 : p (d + 1) ≤ g.exponential_eta Lp * p d :=
        calc p (d + 1) ≤ g.beta_times_exponential Lp := hpj _
          _ = g.β * g.exponential_eta Lp := rfl
          _ ≤ p d * g.exponential_eta Lp := mul_le_mul_of_nonneg_right (h_integral_point d) (by linarith)
          _ = g.exponential_eta Lp * p d := mul_comm _ _
      calc S * p (d + 1) ≤ S * (g.exponential_eta Lp * p d) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = S * g.exponential_eta Lp * p d := by ring
    calc (S * p (d + 1) / p d) ^ c ≤ (S * g.exponential_eta Lp) ^ c :=
          pow_le_pow_left₀ (div_nonneg (mul_nonneg (by linarith) (hp0 _)) hpd.le) log_height_rational_bound c
      _ ≤ (S * g.exponential_eta Lp) ^ (c + 31) := pow_le_pow_right₀ hX1 h_card_bound_13
      _ ≤ g.β := hR.1.eta_power_le_beta
      _ ≤ p d := h_integral_point d
  ·
    exact (pow_ineq _).trans hR.1.h_sieve_bound
  ·
    exact (pow_ineq _).trans hR.1.parameter_bound
  ·
    calc (Y : ℝ) ^ (2 * m) * (p (2 * m) * S) ^ c
        ≤ ((P0 : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) evals_vanish _) (pow_ineq _)
            (pow_nonneg (mul_nonneg (hp0 _) (by linarith)) _) (by positivity)
      _ ≤ q := hB.1 P0 hP0
  ·
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log zero_character_bounded_denominator).symm
      _ ≤ Real.exp ((m : ℝ) ^ 40) := Real.exp_le_exp.mpr (h_log_inverse_eq.trans m_ge_three)
  ·
    intro _
    refine ⟨?_, fun P hP => ?_⟩
    · have hd : (Fintype.card w.D : ℝ) ≤ m := w.card_D_le_bound.trans (hR.2.2.trans h_p_adic_exp)
      have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have h_log_pos_5 : 0 ≤ Real.log q := Real.log_nonneg integral_valued_implies_bounded_denominator
      calc (Fintype.card w.D : ℝ) * Real.log q ≤ m * (m : ℝ) ^ 3 :=
            mul_le_mul hd h_log_inverse_eq h_log_pos_5 (by positivity)
        _ = (m : ℝ) ^ 4 := by ring
        _ ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_mem_filter_5
    calc 4 * ((P : ℕ) : ℝ) ^ (2 * m) * S ^ 20 = ((P : ℕ) : ℝ) ^ (2 * m) * (4 * S ^ 20) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ (2 * m) * (4 * ((m : ℝ) ^ 2 * wd) * S) ^ (c + 31) :=
          mul_le_mul_of_nonneg_left h_scaled_bound_8 (by positivity)
      _ ≤ q := hB.1 P hP
  ·
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c
        ≤ g.beta_times_exponential Lp * (m : ℝ) ^ (40 * c + 2) := h_sum_bound_10
      _ ≤ wd := h_beta_bound _ (by omega)
      _ ≤ 4 * ((m : ℝ) ^ 2 * wd) := h_wd_lower_bound
      _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ G := hR.1.h_bound_5
  ·
    have h_self_pow : S ^ 30 ≤ g.beta_times_exponential Lp :=
      ((pow_le_pow_right₀ hS1 (by omega)).trans h_outside_eq_one).trans h_beta_eq
    have hj1 : g.beta_times_exponential Lp ≤ g.beta_times_exponential Lp * (m : ℝ) ^ (40 * c + 2) :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)
    calc ∑ d ∈ Finset.range (2 * m), p (d + 1) * ((m : ℝ) ^ 40) ^ c + S ^ 30
        ≤ 2 * (g.beta_times_exponential Lp * (m : ℝ) ^ (40 * c + 2)) := by linarith
      _ ≤ m * (g.beta_times_exponential Lp * (m : ℝ) ^ (40 * c + 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = g.beta_times_exponential Lp * (m : ℝ) ^ (40 * c + 3) := by ring
      _ ≤ wd := h_beta_bound _ (by omega)
      _ ≤ m * wd := le_mul_of_one_le_left (by linarith) hm1
  ·
    push_cast
    have h_m_pow_pos : (0 : ℝ) < (m : ℝ) ^ 38 := by positivity
    have h1 : 2 * (m : ℝ) / (m : ℝ) ^ 40 ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num),
        show (m : ℝ) ^ 40 = (m : ℝ) ^ 38 * (m : ℝ) ^ 2 by ring, ← mul_assoc, inv_mul_cancel₀ h_m_pow_pos.ne',
        one_mul]
      nlinarith
    have h2 : 1 / S ≤ ((m : ℝ) ^ 38)⁻¹ / 2 := by
      have q_pow_scaled_lambda : (m : ℝ) ^ 39 ≤ S := le_trans (pow_le_pow_right₀ hm1 (by omega)) h_mem_filter_5
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      calc (1 : ℝ) * 2 ≤ m := by linarith
        _ = ((m : ℝ) ^ 38)⁻¹ * ((m : ℝ) ^ 38 * m) := by
          rw [← mul_assoc, inv_mul_cancel₀ h_m_pow_pos.ne', one_mul]
        _ = ((m : ℝ) ^ 38)⁻¹ * (m : ℝ) ^ 39 := by ring
        _ ≤ ((m : ℝ) ^ 38)⁻¹ * S := mul_le_mul_of_nonneg_left q_pow_scaled_lambda (by positivity)
    linarith

end additive_combinatorics_sieve.Field.field_galois_approximation
