module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section
namespace spectral_character_approximation.normalization_structure.weight_property_preservation

theorem exists_intermediate_moduli {y b T β τ Θ : ℝ} {r c : ℕ} (hy : 1 ≤ y) (hensel_lift_result : Real.log y ≤ Θ) (hb : 100 ≤ b)
    (hlb : Real.log b ≤ Θ) (analytic_approx : 1 ≤ T) (h_t_upper : T ≤ b) (hr : (r : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ)
    (bounded_integral_power_and_root : Θ ^ (c + 31) ≤ T ^ (1 / 1000 : ℝ)) (hβ : 0 < β) (h_beta_lt_bound : b = β * T) (hτ : β⁻¹ ≤ τ) :
    ∃ q q' : ℕ, 0 < q ∧ 0 < q' ∧ (q' : ℝ) * 3 ^ r * (r + 1) * T ^ 10 ≤ q ∧ y * b ^ c ≤ q ∧
      Real.log q + Real.log q' ≤ T ^ (1 / 1000 : ℝ) ∧ Real.log q' ≤ 3 * Θ + 1 ∧ 10 * y * T ≤ τ * q' := by
  have valuation_subring_integral : 0 < T := by linarith
  have hb1 : (1 : ℝ) ≤ b := by linarith
  have corollary_Q : b ≠ 0 := by positivity
  have hy0 : y ≠ 0 := by positivity
  have h_cast_nonneg_4 : 0 < Θ := by linarith
  have linear_le_tower : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  set x' : ℝ := y * b ^ 2 with hx'
  have h_y_le_x_prime : y ≤ x' := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hb1)
  have h_x_prime_exists : 1 ≤ x' := hy.trans h_y_le_x_prime
  have le_ceil_2 : x' ≤ (⌈x'⌉₊ : ℝ) := Nat.le_ceil _
  have h_ceil_le_two_x : (⌈x'⌉₊ : ℝ) ≤ 2 * x' := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_radius : (1 : ℝ) ≤ ⌈x'⌉₊ := h_x_prime_exists.trans le_ceil_2
  set X : ℝ := 3 ^ r * (r + 1) * T ^ 10 * b ^ c with h_deriv_continuous
  have h_card_bound_38 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
  have h_rprime_le_card : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have t_plus_s1_ne : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ analytic_approx
  have hbc : (1 : ℝ) ≤ b ^ c := one_le_pow₀ hb1
  have h_log_height_nonneg_4 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_card_bound_38 h_rprime_le_card) t_plus_s1_ne
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le h_log_height_nonneg_4 hbc
  have h_analytic_at : 3 ^ r * (r + 1) * T ^ 10 ≤ X := le_mul_of_one_le_right (by linarith) hbc
  have h_witness_59 : b ^ c ≤ X := le_mul_of_one_le_left (by linarith) h_log_height_nonneg_4
  set q' : ℕ := ⌈x'⌉₊ with h_deriv_property
  have h_interp_bound : (q' : ℝ) * X ≤ (⌈(q' : ℝ) * X⌉₊ : ℝ) := Nat.le_ceil _
  have one_le_mul_2 : (1 : ℝ) ≤ (q' : ℝ) * X := one_le_mul_of_one_le_of_one_le h_radius hX1
  have h_interp_bound_2 : (⌈(q' : ℝ) * X⌉₊ : ℝ) ≤ 2 * ((q' : ℝ) * X) :=
    (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  set q : ℕ := ⌈(q' : ℝ) * X⌉₊ with h_fourth_component
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q := one_le_mul_2.trans h_interp_bound
  have h_l_eq_q : Real.log q' ≤ 3 * Θ + 1 := by
    calc Real.log q' ≤ Real.log (2 * x') := Real.log_le_log (by linarith) h_ceil_le_two_x
      _ = Real.log 2 + (Real.log y + 2 * Real.log b) := by
          rw [hx', Real.log_mul (by norm_num) (mul_ne_zero hy0 (pow_ne_zero _ corollary_Q)),
            Real.log_mul hy0 (pow_ne_zero _ corollary_Q), Real.log_pow]
          push_cast
          ring
      _ ≤ 3 * Θ + 1 := by linarith
  have log_nonneg_11 : 0 ≤ Real.log q' := Real.log_nonneg h_radius
  have h_le_bound_2 : Real.log X ≤ (c + 13) * Θ := by
    have h_witness_37 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hlr : Real.log ((r : ℝ) + 1) ≤ r := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < r + 1); linarith
    have h_u_exists : Real.log T ≤ Θ := (Real.log_le_log valuation_subring_integral h_t_upper).trans hlb
    have e : Real.log X = r * Real.log 3 + Real.log ((r : ℝ) + 1) + 10 * Real.log T + c * Real.log b := by
      have h3 : (3 : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by norm_num)
      have hr0 : (r : ℝ) + 1 ≠ 0 := by positivity
      have hT' : T ^ 10 ≠ 0 := pow_ne_zero _ valuation_subring_integral.ne'
      rw [h_deriv_continuous, Real.log_mul (mul_ne_zero (mul_ne_zero h3 hr0) hT') (pow_ne_zero _ corollary_Q),
        Real.log_mul (mul_ne_zero h3 hr0) hT', Real.log_mul h3 hr0, Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast
      ring
    have h1 : (r : ℝ) * Real.log 3 ≤ r * 2 := mul_le_mul_of_nonneg_left h_witness_37 (Nat.cast_nonneg _)
    have h2 : (c : ℝ) * Real.log b ≤ c * Θ := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg _)
    rw [e]
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  have hlq : Real.log q ≤ (c + 18) * Θ := by
    calc Real.log q ≤ Real.log (2 * ((q' : ℝ) * X)) := Real.log_le_log (by linarith) h_interp_bound_2
      _ = Real.log 2 + Real.log q' + Real.log X := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity)]
          ring
      _ ≤ (c + 18) * Θ := by nlinarith
  refine ⟨q, q', by exact_mod_cast (show (0 : ℝ) < q by linarith), by exact_mod_cast (show (0 : ℝ) < q' by linarith),
    ?_, ?_, ?_, h_l_eq_q, ?_⟩
  · calc (q' : ℝ) * 3 ^ r * (r + 1) * T ^ 10 = (q' : ℝ) * (3 ^ r * (r + 1) * T ^ 10) := by ring
      _ ≤ (q' : ℝ) * X := mul_le_mul_of_nonneg_left h_analytic_at (by linarith)
      _ ≤ q := h_interp_bound
  · calc y * b ^ c ≤ (q' : ℝ) * X :=
          mul_le_mul (h_y_le_x_prime.trans le_ceil_2) h_witness_59 (by positivity) (by linarith)
      _ ≤ q := h_interp_bound
  · have hb2 := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (c + 30)
    have h2p : (2 : ℝ) ^ (c + 30) ≤ Θ ^ (c + 30) := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hk : ((c : ℝ) + 30) * Θ ≤ Θ ^ (c + 31) := by
      rw [pow_succ]
      norm_num at hb2
      exact mul_le_mul_of_nonneg_right (by linarith) h_cast_nonneg_4.le
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    nlinarith
  · have e : β⁻¹ * x' = y * b * T := by rw [hx', h_beta_lt_bound]; field_simp
    calc 10 * y * T = y * T * 10 := by ring
      _ ≤ y * T * b := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = β⁻¹ * x' := by rw [e]; ring
      _ ≤ β⁻¹ * q' := mul_le_mul_of_nonneg_left le_ceil_2 (inv_nonneg.2 hβ.le)
      _ ≤ τ * q' := mul_le_mul_of_nonneg_right hτ (by linarith)

end spectral_character_approximation.normalization_structure.weight_property_preservation
