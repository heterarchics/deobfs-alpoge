module
public import Proofs.sieve_parameter_constraints
public import Proofs.modular_assignment_setup

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace additive_combinatorics_sieve
namespace fiberwise_counting_bounds

section exponential_log_bounds
variable {κ : ℕ} {ω : prime_weight_structure} {g : Parameters} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem S_power_ten_le_wd (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) : S ^ 10 ≤ wd := by
  have hS : (100 : ℝ) ≤ S := quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth.1
  have coord_i_le_k_sq : 1 ≤ g.exponential_eta L := by
    unfold Parameters.exponential_eta
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_3.le)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) quadratic_fourier_bound.m_ge
  have h1 : S ^ 10 ≤ S ^ κ := pow_le_pow_right₀ (by linarith) quadratic_fourier_bound.kappa_lower_bound
  have h2 : S ^ κ ≤ (S * g.exponential_eta L) ^ κ :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) coord_i_le_k_sq) κ
  have h3 : g.β ≤ g.beta_times_exponential L := by
    unfold Parameters.beta_times_exponential
    exact le_mul_of_one_le_right g.beta_pos_x.le coord_i_le_k_sq
  have h4 : g.beta_times_exponential L ≤ g.beta_times_exponential L * (m : ℝ) ^ (40 * κ + 2) :=
    le_mul_of_one_le_right (g.beta_pos_x.le.trans h3) (one_le_pow₀ hm1)
  linarith [quadratic_fourier_bound.eta_power_le_beta, quadratic_fourier_bound.h_eta_bound_5]

theorem counting_and_lower_bound (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) {n q : ℕ}
    (hq : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd n q) (ι : Type) [Fintype ι] [DecidableEq ι] :
    parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  have hS : (100 : ℝ) ≤ S := quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) quadratic_fourier_bound.m_ge
  have h_wd_eq := S_power_ten_le_wd quadratic_fourier_bound
  have hX : S ^ 11 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : S ^ 10 ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
      have h_nonneg_val_2 : 0 < wd := lt_of_lt_of_le (by positivity) h_wd_eq
      have : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_nonneg_val_2.le (one_le_pow₀ hm1)
      linarith
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := le_trans (one_le_pow₀ (by linarith)) hX
  have four_k_eq : 8 * S ^ 40 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
    have eval_sum_result : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ hX1 quadratic_fourier_bound.kappa_lower_bound
    have hd_one_one : (S ^ 11) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hX 10
    have h_seven_ne_zero : (8 : ℝ) ≤ S ^ 70 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
    have : 8 * S ^ 40 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]
      calc 8 * S ^ 40 ≤ S ^ 70 * S ^ 40 := mul_le_mul_of_nonneg_right h_seven_ne_zero (by positivity)
        _ = S ^ 110 := by ring
    linarith
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [quadratic_fourier_bound.ell_lower_bound_2]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [quadratic_fourier_bound.kappa_lower_bound] : κ ≠ 0)
    linarith [quadratic_fourier_bound.power_bound_3, quadratic_fourier_bound.ell_lower_bound_2]
  have nonvanishing_log_representation : Real.log q ≤ S := by
    have h3 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [quadratic_fourier_bound.ell_lower_bound_2]) hℓ 2
      nlinarith
    have h4 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [quadratic_fourier_bound.kappa_lower_bound])
    linarith [hq.2, quadratic_fourier_bound.s_lower_bound_2]
  have hP : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
    intro P hP
    have := hq.1 P hP
    have h_find_spec_3 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    nlinarith
  refine ⟨fun _ => ⟨nonvanishing_log_representation, fun P hP' => ?_⟩, hP⟩
  have z_sub_x_ne_zero := hP P hP'
  have h_find_spec_3 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
  have h_pow_le_pow_33 : S ^ 20 ≤ S ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
  show 4 * (P : ℝ) ^ n * S ^ 20 ≤ q
  have : 4 * (P : ℝ) ^ n * S ^ 20 ≤ 8 * (P : ℝ) ^ n * S ^ 40 := by
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  linarith

theorem counting_hypothesis_monotone (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) {κ' n q : ℕ} (hκ : κ' ≤ κ)
    (hq : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd n q) : sieving_condition_additive_combinatorics_sieve κ' ω m ℓ S wd n q := by
  have hS : (100 : ℝ) ≤ S := quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) quadratic_fourier_bound.m_ge
  have h_wd_eq := S_power_ten_le_wd quadratic_fourier_bound
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have h1 : (1 : ℝ) ≤ wd := le_trans (one_le_pow₀ (by linarith)) h_wd_eq
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le h2 h1
    nlinarith
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hκ) (by positivity)

theorem counting_exponent_reduction (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) {q : ℕ}
    (hq : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd (2 * m) q) : sieving_condition_additive_combinatorics_sieve κ ω m ℓ S wd 1 q := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) quadratic_fourier_bound.m_ge
  have hm : 1 ≤ 2 * m := by
    have : 1 ≤ m := by exact_mod_cast hm1
    omega
  have hS : (100 : ℝ) ≤ S := quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth.1
  have h_nonneg_val_2 : 0 < wd := lt_of_lt_of_le (by positivity) (S_power_ten_le_wd quadratic_fourier_bound)
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans (by norm_num) (ω.prime_lower_bound_2 P hP))
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hP1 hm)
    (pow_nonneg (by positivity) _)

theorem small_error_inequalities_sieve_majorant_parameter_bounds (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ ((m : ℝ) ^ 30)⁻¹) :
    (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 3 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S ≤ 1 ∧
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 + 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 *
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e) * (2 * m * ℓ) ≤
        (((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2 := by
  have hx : (10 : ℝ) ^ 6 ≤ m := quadratic_fourier_bound.m_ge
  have hx0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hx
  have hx1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hx
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hA := quadratic_fourier_bound.infl_bound_via_A
  have h_self_pow : (m : ℝ) ^ 30 ≤ S := le_trans (pow_le_pow_right₀ hx1 (by linarith [quadratic_fourier_bound.kappa_lower_bound])) quadratic_fourier_bound.s_lower_bound_2
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [quadratic_fourier_bound.ell_lower_bound_2]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [quadratic_fourier_bound.kappa_lower_bound] : κ ≠ 0)
    linarith [quadratic_fourier_bound.power_bound_3, quadratic_fourier_bound.ell_lower_bound_2]
  have nonneg_l : 0 ≤ ℓ := by linarith [quadratic_fourier_bound.ell_lower_bound_2]
  set U : ℝ := ((m : ℝ) ^ 24)⁻¹ with hU
  have h_bound_57 : 0 ≤ U := by positivity
  have matrix_right_inverse : (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ ≤ 2 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hA
      _ = 2 * U * (m : ℝ) ^ 30 := by rw [hU]; field_simp
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ h_poly_coeff_nonneg hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have matrix_left_inverse : ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ ≤ 4 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := hA2
      _ ≤ 4 * (m : ℝ) ^ 14 := by
        have : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 14 := pow_le_pow_right₀ hx1 (by norm_num)
        linarith
      _ = 4 * U * (m : ℝ) ^ 38 := by rw [hU]; field_simp
  have inv_m_pow_le_u : ((m : ℝ) ^ 30)⁻¹ ≤ U := by
    rw [hU]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
  have unit_shift_lemma : 1 / S ≤ U := by
    rw [one_div]
    exact le_trans (inv_anti₀ (by positivity) h_self_pow) inv_m_pow_le_u
  have hS0 : 0 ≤ 1 / S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) h_self_pow
    positivity
  have alg_struct : U ≤ 1 / 100 := by
    rw [hU, inv_le_comm₀ (by positivity) (by norm_num)]
    calc ((1 : ℝ) / 100)⁻¹ = 100 := by norm_num
      _ ≤ (m : ℝ) := by linarith
      _ ≤ (m : ℝ) ^ 24 := le_self_pow₀ hx1 (by norm_num)
  have ha0 : 0 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by positivity
  have corollary_Q : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ := by positivity
  have three_div_s : 3 / S = 3 * (1 / S) := by ring
  have h_scaled_bound_8 : 4 / S = 4 * (1 / S) := by ring
  refine ⟨by linarith, by linarith, by rw [three_div_s]; linarith, by rw [h_scaled_bound_8]; linarith, ?_⟩
  set E := (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e with hE
  have h_pow_bound_23 : E ≤ 16 * U := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have h_e_eq_zero : 0 ≤ E := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have norm_nonneg_z : 0 ≤ 2 * (m : ℝ) * ℓ := by positivity
  have hz : 2 * (m : ℝ) * ℓ ≤ 2 * (m : ℝ) * m := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have hB0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 := by positivity
  have step : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 * E * (2 * m * ℓ) ≤
      10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) := by
    have h1 : (((2 : ℝ) ^ h) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hA2 hB0
    have h2 := mul_le_mul h1 h_pow_bound_23 h_e_eq_zero (by positivity)
    have h3 := mul_le_mul h2 hz norm_nonneg_z (by positivity)
    nlinarith
  have h_aux_8 : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) =
      ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) := by
    rw [hU]; field_simp; norm_num
  have h_one_le_pow_19 : 2560000 * ((m : ℝ) ^ 10)⁻¹ ≤ ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 6)
    calc (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := this
      _ = ((m : ℝ) ^ 4)⁻¹ * (m : ℝ) ^ 10 := by field_simp
  have hsq : (((m : ℝ) ^ 2)⁻¹) ^ 2 = ((m : ℝ) ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [hsq]
  have : ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hB0
  nlinarith

theorem growth_bound_chain_sieve_majorant_parameter_bounds (quadratic_fourier_bound : parameter_constraints_structure_additive_combinatorics_sieve κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + 3 * S ^ 30 ≤ G ∧
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + S ^ 31 ≤
        ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3) ∧
      (((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ ω.Λ := by
  have hS : (100 : ℝ) ≤ S := quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) quadratic_fourier_bound.m_ge
  have h_one_le_l : (1 : ℝ) ≤ 200 * ℓ := by linarith [quadratic_fourier_bound.ell_lower_bound_2]
  have hκ := quadratic_fourier_bound.kappa_lower_bound
  have coord_i_le_k_sq : 1 ≤ g.exponential_eta L := by
    unfold Parameters.exponential_eta
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.h_eta_pos_3.le)
  have hk : S ^ 10 ≤ (k : ℝ) := le_trans (pow_le_pow_right₀ (by linarith) hκ) quadratic_fourier_bound.cur_k_pow_60_le_T
  have from_membership : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ (by linarith)) hk
  have h_local_property : S ^ 11 ≤ (k : ℝ) * S := by
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ (k : ℝ) * S := mul_le_mul_of_nonneg_right hk (by linarith)
  have h_one_le_ks : (1 : ℝ) ≤ (k : ℝ) * S := le_trans (one_le_pow₀ (by linarith)) h_local_property
  have hβ : S ^ 31 ≤ g.β := by
    have h1 : (S ^ 11) ^ 10 ≤ ((k : ℝ) * S) ^ 10 := pow_le_pow_left₀ (by positivity) h_local_property 10
    have h2 : ((k : ℝ) * S) ^ 10 ≤ ((k : ℝ) * S) ^ κ := pow_le_pow_right₀ h_one_le_ks hκ
    have h3 : ((k : ℝ) * S) ^ κ ≤ (k : ℝ) * ((k : ℝ) * S) ^ κ :=
      le_mul_of_one_le_left (by positivity) from_membership
    have h4 : S ^ 31 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [quadratic_fourier_bound.kappa_constraint]
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hj : g.β ≤ g.beta_times_exponential L := by
    unfold Parameters.beta_times_exponential
    exact le_mul_of_one_le_right g.beta_pos_x.le coord_i_le_k_sq
  have hj1 : (1 : ℝ) ≤ g.beta_times_exponential L := le_trans one_le_exp_beta hj
  have h_nilpotent : g.beta_times_exponential L ≤ wd := le_trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)) quadratic_fourier_bound.h_eta_bound_5
  have s_pow_nonneg : S ^ 31 ≤ wd := by linarith
  have h_w_c_inv_g : (1 : ℝ) ≤ wd := by linarith
  have h_m_pow_seven : (m : ℝ) ^ 12 ≤ wd := by
    have h1 : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
    have h2 : (m : ℝ) ^ (40 * κ + 2) ≤ g.beta_times_exponential L * (m : ℝ) ^ (40 * κ + 2) :=
      le_mul_of_one_le_left (by positivity) hj1
    linarith [quadratic_fourier_bound.h_eta_bound_5]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    have := pow_le_pow_left₀ (by positivity) quadratic_fourier_bound.infl_bound_via_A 2
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := this
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hP1 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ h_one_le_l
  have p_eq_maximal_ideal : (200 * ℓ) ^ κ ≤ (m : ℝ) := quadratic_fourier_bound.power_bound_3
  have hc3 : (11 : ℝ) ≤ (200 * ℓ) ^ 3 := by
    have h4 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [quadratic_fourier_bound.ell_lower_bound_2]
    have h5 := pow_le_pow_left₀ (by norm_num) h4 3
    norm_num at h5
    linarith
  set A : ℝ := (2 : ℝ) ^ h with ha_def_2
  set M : ℝ := (m : ℝ) * wd with matrix_def_proof
  set minimal_idempotent_structure : ℝ := (200 * ℓ) ^ κ with h_idempotent_exists
  have hM1 : wd ≤ M := le_mul_of_one_le_left (by linarith) hm1
  have h_log_height_nonneg_3 : 0 ≤ A ^ 2 * m * M * minimal_idempotent_structure := by positivity
  have hX1 : A * (A * m * M * minimal_idempotent_structure) = A ^ 2 * m * M * minimal_idempotent_structure := by ring
  have h_iterated_bound_4 : A * (A * (5 * (m * M) * minimal_idempotent_structure)) = 5 * (A ^ 2 * m * M * minimal_idempotent_structure) := by ring
  have mul_le_mul_right_6 : (1 : ℝ) ≤ m * minimal_idempotent_structure := one_le_mul_of_one_le_of_one_le hm1 hP1
  have h_one_le_a_sq : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
  have h_extra_26 : A ^ 2 * M ≤ A ^ 2 * m * M * minimal_idempotent_structure := by
    have : A ^ 2 * m * M * minimal_idempotent_structure = A ^ 2 * M * (m * minimal_idempotent_structure) := by ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) mul_le_mul_right_6
  have subalgebra_from_hypotheses_2 : M ≤ A ^ 2 * m * M * minimal_idempotent_structure := le_trans (le_mul_of_one_le_left (by positivity) h_one_le_a_sq) h_extra_26
  have h_dvd_div : S ^ 31 ≤ A ^ 2 * m * M * minimal_idempotent_structure := by linarith
  have hXm : A ^ 2 * m * M * minimal_idempotent_structure ≤ 4 * (m : ℝ) ^ 15 * wd := by
    have h1 : A ^ 2 * m * M * minimal_idempotent_structure ≤ (4 * (m : ℝ) ^ 12) * m * M * m := by
      have hmM : (0 : ℝ) ≤ m * M := by positivity
      calc A ^ 2 * m * M * minimal_idempotent_structure = A ^ 2 * (m * M) * minimal_idempotent_structure := by ring
        _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) * m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hA2 hmM)       p_eq_maximal_ideal (by positivity) (by positivity)
        _ = (4 * (m : ℝ) ^ 12) * m * M * m := by ring
    calc A ^ 2 * m * M * minimal_idempotent_structure ≤ (4 * (m : ℝ) ^ 12) * m * M * m := h1
      _ = 4 * (m : ℝ) ^ 15 * wd := by rw [matrix_def_proof]; ring
  have house_pow_le_pow_instance : (200 * ℓ) ^ (κ + 3) = minimal_idempotent_structure * (200 * ℓ) ^ 3 := by rw [h_idempotent_exists, pow_add]
  refine ⟨?_, ?_, ?_⟩
  ·
    have wronskian_valuation_bounds : 256 * (m : ℝ) ^ 15 * wd ≤ G := by
      have h_decomp_5 : (m : ℝ) ^ 7 ≤ wd ^ 3 := by
        have : wd ≤ wd ^ 3 := le_self_pow₀ h_w_c_inv_g (by norm_num)
        have : (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 12 := pow_le_pow_right₀ hm1 (by norm_num)
        linarith
      have : 256 * (m : ℝ) ^ 15 * wd ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have e : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by ring
        rw [e]
        have e2 : 256 * (m : ℝ) ^ 15 * wd = 256 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left h_decomp_5 (by positivity)
      linarith [quadratic_fourier_bound.h_bound_5]
    have term_vzvylp : 12 * S ^ 31 ≤ G := by
      have u_pow_pos : (12 : ℝ) ≤ S ^ 19 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
      have : 12 * S ^ 31 ≤ S ^ 50 := by
        calc 12 * S ^ 31 ≤ S ^ 19 * S ^ 31 := mul_le_mul_of_nonneg_right u_pow_pos (by positivity)
          _ = S ^ 50 := by ring
      linarith [quadratic_fourier_bound.main_hypothesis_implies_ultrafilter_growth.2.1]
    have h_pow_le_7 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hX1, h_iterated_bound_4]
    nlinarith
  ·
    rw [hX1, h_iterated_bound_4, house_pow_le_pow_instance]
    have : 11 * (A ^ 2 * m * M * minimal_idempotent_structure) ≤ A ^ 2 * m * M * (minimal_idempotent_structure * (200 * ℓ) ^ 3) := by
      have e : A ^ 2 * m * M * (minimal_idempotent_structure * (200 * ℓ) ^ 3) = (A ^ 2 * m * M * minimal_idempotent_structure) * (200 * ℓ) ^ 3 := by ring
      rw [e, mul_comm 11]
      exact mul_le_mul_of_nonneg_left hc3 h_log_height_nonneg_3
    linarith
  ·
    have h_nu_bound : (200 * ℓ) ^ (κ + 3) ≤ (m : ℝ) ^ 2 := by
      have h1 : (200 * ℓ) ^ (κ + 3) ≤ (200 * ℓ) ^ (κ + κ) := pow_le_pow_right₀ h_one_le_l (by omega)
      have h2 : (200 * ℓ) ^ (κ + κ) = minimal_idempotent_structure * minimal_idempotent_structure := by rw [h_idempotent_exists, pow_add]
      have h3 : minimal_idempotent_structure * minimal_idempotent_structure ≤ (m : ℝ) * m := mul_le_mul p_eq_maximal_ideal p_eq_maximal_ideal (by positivity) (by positivity)
      nlinarith
    have hpr : A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ 4 * (m : ℝ) ^ 16 * wd := by
      calc A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ (4 * (m : ℝ) ^ 12) * m * M * (m : ℝ) ^ 2 := by
            apply mul_le_mul _ h_nu_bound (by positivity) (by positivity)
            have hmM : (0 : ℝ) ≤ m * M := by positivity
            calc A ^ 2 * m * M = A ^ 2 * (m * M) := by ring
              _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) := mul_le_mul_of_nonneg_right hA2 hmM
              _ = (4 * (m : ℝ) ^ 12) * m * M := by ring
        _ = 4 * (m : ℝ) ^ 16 * wd := by rw [matrix_def_proof]; ring
    have lift_exists : 0 ≤ A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) := by positivity
    have hsq : (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ 16 * (m : ℝ) ^ 32 * wd ^ 2 := by
      calc (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ (4 * (m : ℝ) ^ 16 * wd) ^ 2 :=
            pow_le_pow_left₀ lift_exists hpr 2
        _ = 16 * (m : ℝ) ^ 32 * wd ^ 2 := by ring
    have jac_det_field : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_w_c_inv_g
      nlinarith
    have one_point_weighted_sum_probabilistic_independence_bounds : 16 * (m : ℝ) ^ 32 * wd ^ 2 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 := by
      have j_inv_cubed_eq : (m : ℝ) ^ 12 ≤ wd ^ 8 := le_trans h_m_pow_seven (le_self_pow₀ h_w_c_inv_g (by norm_num))
      have h_s_ge_ten : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ (by linarith)
      have e : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 = 4 ^ 10 * ((m : ℝ) ^ 20 * wd ^ 2) * wd ^ 8 * S ^ 10 := by ring
      rw [e]
      have e2 : 16 * (m : ℝ) ^ 32 * wd ^ 2 = 16 * ((m : ℝ) ^ 20 * wd ^ 2) * (m : ℝ) ^ 12 * 1 := by ring
      rw [e2]
      have hb : (0 : ℝ) ≤ (m : ℝ) ^ 20 * wd ^ 2 := by positivity
      apply mul_le_mul _ h_s_ge_ten (by norm_num) (by positivity)
      apply mul_le_mul _ j_inv_cubed_eq (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) hb
    have h_le_self_pow : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ jac_det_field hκ
    linarith [quadratic_fourier_bound.parameter_bound]

end exponential_log_bounds

end fiberwise_counting_bounds
end additive_combinatorics_sieve
