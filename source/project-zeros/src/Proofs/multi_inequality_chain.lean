module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.grid_index_bounds.multi_inequality_chain

theorem multi_inequality_chain_2 {A A₁ h₁ CP x η w_real : ℝ} {n eq eA h₀ : ℕ} (homogeneous_ideal_mem : 4 ≤ A) (hA₁ : A₁ = 30 * A + 40)
    (hh₁ : A₁ ≤ h₁) (h1_ne_zero : 20 * A + 20 ≤ h₁) (h_intro_4 : 1 ≤ CP) (h_x_le_shift : 10 ^ 4 ≤ x) (h_cc_nonzero : 0 < η)
    (hη : η ≤ x ^ (-h₁)) (hn1 : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (l_pos : 0 ≤ Real.log x)
    (block_decomp_2 : Real.log x ^ 6 ≤ x) (hypothesis_ref_2 : 10 ^ 4 * (CP + 1) * Real.log x ^ 6 ≤ n)
    (heq : (eq : ℝ) ≤ 2 * n * Real.log x ^ 3) (h_result_13 : eA ≤ eq)
    (log_two_half : x ^ (2 * A + 2) < 2 ^ h₀) (h_log_two : (2 : ℝ) ^ h₀ ≤ 2 * x ^ (2 * A + 2))
    (hε0 : 0 ≤ w_real) (hε : w_real ≤ (n : ℝ) ^ (-3 : ℝ) + x ^ (-(A₁ / 3))) :
    (w_real + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) ≤ 1 / 2 ∧
    (2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀)) * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 ∧
    2 ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
        Real.sqrt (n / 2 ^ h₀) + 3 * η ≤ x ^ (-A) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have n1_bound : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) < n := by linarith
  have h_rpow_nonneg_3 : ∀ a : ℝ, 0 ≤ x ^ a := fun a => Real.rpow_nonneg hx0.le a
  have xle : ∀ a b : ℝ, a ≤ b → x ^ a ≤ x ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hx1 h
  have h_rpow_add : ∀ a b : ℝ, x ^ a * x ^ b = x ^ (a + b) := fun a b => (Real.rpow_add hx0 a b).symm
  have inv_in_set_2 : x ^ (-1 : ℝ) ≤ 1 / 10 ^ 4 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h_x_le_shift
  have key : ∀ c : ℝ, c ≤ -A - 1 → x ^ c ≤ x ^ (-A) / 10 ^ 4 := by
    intro c hc
    calc x ^ c ≤ x ^ (-A + -1) := xle _ _ (by linarith)
      _ = x ^ (-A) * x ^ (-1 : ℝ) := (h_rpow_add _ _).symm
      _ ≤ x ^ (-A) * (1 / 10 ^ 4) := mul_le_mul_of_nonneg_left inv_in_set_2 (h_rpow_nonneg_3 _)
      _ = x ^ (-A) / 10 ^ 4 := by ring
  have height_eq_one_when_in_ring : x ^ (-A) ≤ 1 := (xle _ _ (by linarith)).trans_eq (Real.rpow_zero x)
  have height_of_finite_family_nonneg : 0 ≤ x ^ (-A) := h_rpow_nonneg_3 _
  have complexification_tensor_lift : 1 ≤ Real.log x := by
    have he : Real.exp 1 ≤ x := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) he
  have h_log_pow_ge_one : 1 ≤ Real.log x ^ 6 := one_le_pow₀ complexification_tensor_lift
  have log_power_bound_2 : 10 ^ 4 * Real.log x ^ 6 ≤ n := by
    nlinarith only [hypothesis_ref_2, mul_nonneg (by linarith : (0 : ℝ) ≤ CP) (by positivity : (0 : ℝ) ≤ Real.log x ^ 6)]
  have h_bound_x : CP ≤ x / 10 ^ 4 := by
    nlinarith only [hypothesis_ref_2, hnx, mul_le_mul_of_nonneg_left h_log_pow_ge_one (by linarith : (0 : ℝ) ≤ CP + 1)]
  have heq2 : (eq : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
    calc (eq : ℝ) ^ 2 = (eq : ℝ) * eq := sq _
      _ ≤ (2 * n * Real.log x ^ 3) * (2 * n * Real.log x ^ 3) :=
          mul_self_le_mul_self (Nat.cast_nonneg _) heq
      _ = 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by ring
  have h_sqrt_nonneg_5 : Real.sqrt η ≤ x ^ (-(A₁ / 2)) := by
    have h_coeff_eq_5 : η ≤ x ^ (-(A₁ / 2)) * x ^ (-(A₁ / 2)) := by
      rw [h_rpow_add]; exact hη.trans (xle _ _ (by linarith))
    exact (Real.sqrt_le_sqrt h_coeff_eq_5).trans_eq (Real.sqrt_mul_self (h_rpow_nonneg_3 _))
  have h_y_in_ball : Real.sqrt η ≤ x ^ (-(A₁ / 4)) := h_sqrt_nonneg_5.trans (xle _ _ (by linarith))
  have hB : CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η) ≤
      (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
    calc CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)
        ≤ (x / 10 ^ 4) * x * (3 * x ^ (-(A₁ / 4))) :=
          mul_le_mul (mul_le_mul h_bound_x hnx quadratic_form_real_part_nonnegativity.le (div_nonneg hx0.le (by norm_num))) (by linarith)
            (add_nonneg (add_nonneg (h_rpow_nonneg_3 _) (h_rpow_nonneg_3 _)) (Real.sqrt_nonneg _))
            (mul_nonneg (div_nonneg hx0.le (by norm_num)) hx0.le)
      _ = 3 / 10 ^ 4 * (x ^ (2 : ℝ) * x ^ (-(A₁ / 4))) := by rw [Real.rpow_two]; ring
      _ = 3 / 10 ^ 4 * x ^ ((2 : ℝ) + -(A₁ / 4)) := by rw [h_rpow_add]
      _ ≤ 3 / 10 ^ 4 * (x ^ (-3 * A - 2) * x ^ (-3 * A - 2)) := by
          rw [h_rpow_add]; exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
      _ ≤ (x ^ (-3 * A - 2) / 16) * (x ^ (-3 * A - 2) / 16) := by
          nlinarith only [mul_nonneg (h_rpow_nonneg_3 (-3 * A - 2)) (h_rpow_nonneg_3 (-3 * A - 2))]
  have h_param_bounds_3 : Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-3 * A - 2) / 16 :=
    (Real.sqrt_le_sqrt hB).trans_eq (Real.sqrt_mul_self (div_nonneg (h_rpow_nonneg_3 _) (by norm_num)))
  have analytic_approx : (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) ≤
      x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η))
        ≤ (2 * x ^ (2 * A + 2)) * (x ^ (-3 * A - 2) / 16) :=
          mul_le_mul h_log_two h_param_bounds_3 (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (h_rpow_nonneg_3 _))
      _ = (x ^ (2 * A + 2) * x ^ (-3 * A - 2)) / 8 := by ring
      _ = x ^ (-A) / 8 := by rw [h_rpow_add, show 2 * A + 2 + (-3 * A - 2) = -A by ring]
  have iterated_tower_bounds_2 : (2 : ℝ) ^ h₀ * η ≤ x ^ (-A) / 8 := by
    calc (2 : ℝ) ^ h₀ * η ≤ (2 * x ^ (2 * A + 2)) * x ^ (-h₁) :=
          mul_le_mul h_log_two hη h_cc_nonzero.le (mul_nonneg (by norm_num) (h_rpow_nonneg_3 _))
      _ = 2 * x ^ (2 * A + 2 + -h₁) := by rw [mul_assoc, h_rpow_add]
      _ ≤ 2 * (x ^ (-A) / 10 ^ 4) := by
          exact mul_le_mul_of_nonneg_left (key _ (by linarith)) (by norm_num)
      _ ≤ x ^ (-A) / 8 := by linarith
  have implies_chain_step : Real.sqrt (n / 2 ^ h₀) ≤ x ^ (-A) / 8 := by
    have hp : (0 : ℝ) < 2 ^ h₀ := by positivity
    have e : x ^ (-A) * x ^ (-A) * x ^ (2 * A + 2) = x ^ 2 := by
      rw [h_rpow_add, h_rpow_add, show -A + -A + (2 * A + 2) = (2 : ℝ) by ring, Real.rpow_two]
    have h_coeff_eq_5 : (n : ℝ) / 2 ^ h₀ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) := by
      rw [div_le_iff₀ hp]
      calc (n : ℝ) ≤ x := hnx
        _ ≤ x ^ 2 / 64 := by nlinarith only [mul_le_mul_of_nonneg_left h_x_le_shift hx0.le, h_x_le_shift]
        _ = (x ^ (-A) / 8) * (x ^ (-A) / 8) * x ^ (2 * A + 2) := by rw [← e]; ring
        _ ≤ (x ^ (-A) / 8) * (x ^ (-A) / 8) * 2 ^ h₀ :=
            mul_le_mul_of_nonneg_left log_two_half.le
              (mul_nonneg (div_nonneg height_of_finite_family_nonneg (by norm_num)) (div_nonneg height_of_finite_family_nonneg (by norm_num)))
    exact (Real.sqrt_le_sqrt h_coeff_eq_5).trans_eq (Real.sqrt_mul_self (div_nonneg height_of_finite_family_nonneg (by norm_num)))
  have hQ : (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) ≤ 3 * x ^ (-A) / 8 := by
    rw [mul_add]; linarith only [analytic_approx, iterated_tower_bounds_2, implies_chain_step]
  have h_log_height_nonneg_2 : 0 ≤ (2 : ℝ) ^ h₀ * (Real.sqrt (CP * n * (x ^ (-(A₁ / 4)) + x ^ (-(A₁ / 4)) + Real.sqrt η)) + η) +
      Real.sqrt (n / 2 ^ h₀) :=
    add_nonneg (mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) h_cc_nonzero.le)) (Real.sqrt_nonneg _)
  have hyL : x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ 1 / 10 ^ 4 := by
    calc x ^ (-(A₁ / 3)) * n * Real.log x ^ 6 ≤ x ^ (-(A₁ / 3)) * x * x :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnx (h_rpow_nonneg_3 _)) block_decomp_2 (by positivity)
            (mul_nonneg (h_rpow_nonneg_3 _) hx0.le)
      _ = x ^ (-(A₁ / 3) + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
      _ ≤ x ^ (-A) / 10 ^ 4 := key _ (by linarith)
      _ ≤ 1 / 10 ^ 4 := by linarith
  have hn3 : (n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3 = 1 := by
    rw [Real.rpow_neg quadratic_form_real_part_nonnegativity.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_mul_cancel₀ (pow_ne_zero 3 quadratic_form_real_part_nonnegativity.ne')
  have hs : w_real + Real.sqrt η ≤ (n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3)) := by
    have : Real.sqrt η ≤ x ^ (-(A₁ / 3)) := h_sqrt_nonneg_5.trans (xle _ _ (by linarith))
    linarith
  have valuation_subring_matrix_transfer : (w_real + Real.sqrt η) * n * (eq : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have hs0 : 0 ≤ w_real + Real.sqrt η := add_nonneg hε0 (Real.sqrt_nonneg _)
    have hK : 0 ≤ (n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) := by positivity
    calc (w_real + Real.sqrt η) * n * (eq : ℝ) ^ 2
        ≤ (w_real + Real.sqrt η) * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left heq2 (mul_nonneg hs0 quadratic_form_real_part_nonnegativity.le)
      _ = (w_real + Real.sqrt η) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) := by ring
      _ ≤ ((n : ℝ) ^ (-3 : ℝ) + 2 * x ^ (-(A₁ / 3))) * ((n : ℝ) * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6)) :=
          mul_le_mul_of_nonneg_right hs hK
      _ = 4 * Real.log x ^ 6 * ((n : ℝ) ^ (-3 : ℝ) * (n : ℝ) ^ 3) +
            8 * (x ^ (-(A₁ / 3)) * n * Real.log x ^ 6) * (n : ℝ) ^ 2 := by ring
      _ ≤ (n : ℝ) ^ 2 := by
          rw [hn3]
          have z_sub_x_ne_zero := mul_le_mul_of_nonneg_right hyL (sq_nonneg (n : ℝ))
          have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left quadratic_form_real_part_nonnegativity.le n1_bound
          linarith only [z_sub_x_ne_zero, hnn, log_power_bound_2]
  have gaussian_sum_period_domain : ∀ Q : ℝ, 0 ≤ Q → Q ≤ 3 * x ^ (-A) / 8 →
      Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ (n : ℝ) ^ 2 := by
    intro Q h_degree_bound_3 hQ'
    have linear_le_tower : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h_last_bound_3 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    have h_log_two_bound_2 : (eA : ℝ) * Real.log 2 ≤ eq :=
      (mul_le_of_le_one_right (Nat.cast_nonneg _) linear_le_tower).trans (by exact_mod_cast h_result_13)
    have h_log_bound_71 : ((eA : ℝ) * Real.log 2) ^ 2 ≤ 4 * (n : ℝ) ^ 2 * Real.log x ^ 6 := by
      calc ((eA : ℝ) * Real.log 2) ^ 2 = ((eA : ℝ) * Real.log 2) * ((eA : ℝ) * Real.log 2) := sq _
        _ ≤ (eq : ℝ) * eq := mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg _) h_last_bound_3) h_log_two_bound_2
        _ = (eq : ℝ) ^ 2 := (sq _).symm
        _ ≤ _ := heq2
    have e2 : x ^ (-A) * x * x = x ^ (-A + 2) := by rw [Real.rpow_add hx0, Real.rpow_two]; ring
    have h_log_power_bound : Q * n * Real.log x ^ 6 ≤ 3 / 8 * (1 / 10 ^ 4) := by
      calc Q * n * Real.log x ^ 6 ≤ (3 * x ^ (-A) / 8) * x * x :=
            mul_le_mul (mul_le_mul hQ' hnx quadratic_form_real_part_nonnegativity.le (by linarith)) block_decomp_2 (by positivity)
              (mul_nonneg (by linarith) hx0.le)
        _ = 3 / 8 * (x ^ (-A) * x * x) := by ring
        _ = 3 / 8 * x ^ (-A + 2) := by rw [e2]
        _ ≤ 3 / 8 * x ^ (-1 : ℝ) := by
            exact mul_le_mul_of_nonneg_left (xle _ _ (by linarith)) (by norm_num)
        _ ≤ 3 / 8 * (1 / 10 ^ 4) := by
            exact mul_le_mul_of_nonneg_left inv_in_set_2 (by norm_num)
    calc Q * n * ((eA : ℝ) * Real.log 2) ^ 2 ≤ Q * n * (4 * (n : ℝ) ^ 2 * Real.log x ^ 6) :=
          mul_le_mul_of_nonneg_left h_log_bound_71 (mul_nonneg h_degree_bound_3 quadratic_form_real_part_nonnegativity.le)
      _ ≤ (n : ℝ) ^ 2 := by
          have z_sub_x_ne_zero := mul_le_mul_of_nonneg_right h_log_power_bound (sq_nonneg (n : ℝ))
          linarith only [z_sub_x_ne_zero, sq_nonneg (n : ℝ)]
  have eta_le_bound_2 : 3 * η ≤ 3 * (x ^ (-A) / 10 ^ 4) := by
    have := key (-h₁) (by linarith); linarith
  exact ⟨valuation_subring_matrix_transfer, by linarith only [hQ, height_eq_one_when_in_ring], gaussian_sum_period_domain _ h_log_height_nonneg_2 hQ, by linarith only [hQ, eta_le_bound_2, height_of_finite_family_nonneg]⟩

end spectral_character_approximation.main_sieve_estimate.grid_index_bounds.multi_inequality_chain
