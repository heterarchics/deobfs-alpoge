module

public import Proofs.rational_approximation_base

@[expose] public section

noncomputable section

namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.bounded_by_powers_predicates

variable {B T : ℝ}

def bounded_by_powers_def (B T x : ℝ) (i j : ℕ) : Prop := 0 ≤ x ∧ x ≤ B ^ i * T ^ j

theorem bounded_by_powers_def.mono (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j i' j' : ℕ} (h : bounded_by_powers_def B T x i j)
    (hi : i ≤ i') (hj : j ≤ j') : bounded_by_powers_def B T x i' j' :=
  ⟨h.1, h.2.trans (mul_le_mul (pow_le_pow_right₀ hB hi) (pow_le_pow_right₀ (by linarith) hj)
    (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))⟩

theorem bounded_by_powers_def.mul (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : bounded_by_powers_def B T x i j)
    (hy : bounded_by_powers_def B T y k l) : bounded_by_powers_def B T (x * y) (i + k) (j + l) := by
  refine ⟨mul_nonneg hx.1 hy.1, ?_⟩
  calc x * y ≤ (B ^ i * T ^ j) * (B ^ k * T ^ l) :=
        mul_le_mul hx.2 hy.2 hy.1 (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
    _ = B ^ (i + k) * T ^ (j + l) := by ring

theorem bounded_by_powers_def.add (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : bounded_by_powers_def B T x i j)
    (hy : bounded_by_powers_def B T y k l) : bounded_by_powers_def B T (x + y) (max i k) (max j l + 1) := by
  have hx' := hx.mono hB hT (le_max_left i k) (le_max_left j l)
  have hy' := hy.mono hB hT (le_max_right i k) (le_max_right j l)
  have h0 : 0 ≤ B ^ max i k * T ^ max j l :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  refine ⟨add_nonneg hx.1 hy.1, ?_⟩
  calc x + y ≤ B ^ max i k * T ^ max j l + B ^ max i k * T ^ max j l := add_le_add hx'.2 hy'.2
    _ ≤ T * (B ^ max i k * T ^ max j l) := by nlinarith
    _ = B ^ max i k * T ^ (max j l + 1) := by ring

theorem bounded_by_powers_def.pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : bounded_by_powers_def B T x i j) (n : ℕ) :
    bounded_by_powers_def B T (x ^ n) (i * n) (j * n) := by
  refine ⟨pow_nonneg hx.1 n, ?_⟩
  calc x ^ n ≤ (B ^ i * T ^ j) ^ n := pow_le_pow_left₀ hx.1 hx.2 n
    _ = B ^ (i * n) * T ^ (j * n) := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem bounded_by_powers_def.pred_pow_T (hT : 2 ≤ T) (a : ℕ) : bounded_by_powers_def B T (T ^ a) 0 a :=
  ⟨pow_nonneg (by linarith) a, by simp⟩

theorem bounded_by_powers_def.pred_B (hB : 1 ≤ B) : bounded_by_powers_def B T B 1 0 := ⟨by linarith, by simp⟩

theorem bounded_by_powers_def.small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ T) : bounded_by_powers_def B T x 0 1 :=
  ⟨h0, by simpa using h⟩

theorem bounded_by_powers_def.monotone_first {x y : ℝ} {i j : ℕ} (h0 : 0 ≤ x) (h : x ≤ y) (hy : bounded_by_powers_def B T y i j) :
    bounded_by_powers_def B T x i j :=
  ⟨h0, h.trans hy.2⟩

theorem bounded_by_powers_def.pred_log {x : ℝ} {i j : ℕ} (h1 : 1 ≤ x) (hx : bounded_by_powers_def B T x i j) :
    bounded_by_powers_def B T (Real.log x) i j :=
  hx.monotone_first (Real.log_nonneg h1) ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))

theorem bounded_by_powers_def.pred_div (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ} (hx : bounded_by_powers_def B T x i j)
    (hy : bounded_by_powers_def B T y k l) : bounded_by_powers_def B T (x / y⁻¹) (i + k) (j + l) := by
  rw [div_inv_eq_mul]
  exact hx.mul hB hT hy

theorem bounded_by_powers_def.pred_div_pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x y : ℝ} {i j k l : ℕ}
    (hx : bounded_by_powers_def B T x i j) (hy : bounded_by_powers_def B T y k l) (n : ℕ) :
    bounded_by_powers_def B T (x / y⁻¹ ^ n) (i + k * n) (j + l * n) := by
  rw [inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hy.pow hB hT n)

theorem bounded_by_powers_def.pred_div_nested_pow (hB : 1 ≤ B) (hT : 2 ≤ T) {x y z : ℝ} {i j k l : ℕ}
    (hx : bounded_by_powers_def B T x i j) (hyz : bounded_by_powers_def B T (y * z) k l) (n : ℕ) :
    bounded_by_powers_def B T (x / (y⁻¹ / z) ^ n) (i + k * n) (j + l * n) := by
  rw [div_eq_mul_inv y⁻¹, ← mul_inv, inv_pow, div_inv_eq_mul]
  exact hx.mul hB hT (hyz.pow hB hT n)

theorem bounded_by_powers_def.upper_bound_on_S (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : bounded_by_powers_def B T x i j) {c' : ℕ}
    (hi : i ≤ c') (hj : j ≤ c') : x ≤ (B * T) ^ c' := by
  rw [mul_pow]
  exact (hx.mono hB hT hi hj).2

theorem bounded_by_powers_def.pred_upper_bound_simple (hB : 1 ≤ B) (hT : 2 ≤ T) {x : ℝ} {i j : ℕ} (hx : bounded_by_powers_def B T x i j) {m : ℕ}
    (hi : i ≤ 1) (hj : j ≤ m) : x ≤ B * T ^ m := by
  simpa using (hx.mono hB hT hi hj).2

theorem div_inv_ge_one {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) : 1 ≤ x / y⁻¹ := by
  rw [div_inv_eq_mul]
  exact one_le_mul_of_one_le_of_one_le hx hy

theorem div_nested_bound {x y N : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) (hN : 1 ≤ N) :
    1 ≤ x / (31 * y⁻¹ / N) ∧ x / (31 * y⁻¹ / N) ≤ x * (N * y) := by
  have e : x / (31 * y⁻¹ / N) = x * (N * y) / 31 := by
    rw [div_div_eq_mul_div, div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h1 : 31 ≤ N * y := by nlinarith [mul_le_mul_of_nonneg_right hN (by linarith : (0:ℝ) ≤ y)]
  have h2 : 31 ≤ x * (N * y) := by
    nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ N * y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem div_thirtyone_bound {x y : ℝ} (hx : 1 ≤ x) (hy : 31 ≤ y) :
    1 ≤ x / (31 * y⁻¹) ∧ x / (31 * y⁻¹) ≤ x * y := by
  have e : x / (31 * y⁻¹) = x * y / 31 := by
    rw [div_mul_eq_div_div, div_inv_eq_mul]
    ring
  have h2 : 31 ≤ x * y := by nlinarith [mul_le_mul_of_nonneg_right hx (by linarith : (0:ℝ) ≤ y)]
  rw [e]
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · linarith

theorem inv_pow_T_small {T : ℝ} (hT : 100 ≤ T) {k : ℕ} (hk : 3 ≤ k) : (T ^ k)⁻¹ ≤ 1 / 10 ^ 6 := by
  rw [one_div]
  refine inv_anti₀ (by norm_num) ?_
  calc (10:ℝ) ^ 6 = 100 ^ 3 := by norm_num
    _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    _ ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk

theorem log_expression_bound_bounded_by_powers_predicates {d supported_by_K_only : ℝ} {c cH : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ supported_by_K_only)
    (h_case : supported_by_K_only ≤ T) :
    bounded_by_powers_def B T (B * T ^ cH + supported_by_K_only * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      1 (2 * cH + c + 20) := by
  have iterated_tower_bounds_2 : (2:ℝ) ≤ T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ analytic_approx
  have fourier_parity : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ analytic_approx
  have h2 : bounded_by_powers_def B T 2 0 1 := bounded_by_powers_def.small (by norm_num) iterated_tower_bounds_2
  have hP2 := (bounded_by_powers_def.pred_pow_T (B := B) iterated_tower_bounds_2 cH).add hB iterated_tower_bounds_2 h2
  have supported_by_k_3 : bounded_by_powers_def B T supported_by_K_only 0 1 := bounded_by_powers_def.small (by linarith) h_case
  have pair_fst_arg := (h2.mul hB iterated_tower_bounds_2 hP2).pred_div hB iterated_tower_bounds_2 (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 (c + 10))
  have h1 : (1:ℝ) ≤ 2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹ := div_inv_ge_one (by linarith) fourier_parity
  exact (((bounded_by_powers_def.pred_B hB).mul hB iterated_tower_bounds_2 (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 cH)).add hB iterated_tower_bounds_2
    ((supported_by_k_3.mul hB iterated_tower_bounds_2 hP2).mul hB iterated_tower_bounds_2 (pair_fst_arg.pred_log h1))).mono hB iterated_tower_bounds_2 (by omega) (by omega)

theorem small_error_terms_bound {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (valuation_bound_submodule_2 : 0 ≤ N)
    (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧
      3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ := by
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹) := by
    rw [show c + 10 = c + (2 + 8) by omega, pow_add, pow_add, mul_inv, mul_inv]
  have ha0 : 0 ≤ (T ^ c)⁻¹ := inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _)
  have imaginary_part_inequality : (T ^ c)⁻¹ ≤ 1 / 100 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (hT.trans (le_self_pow₀ analytic_approx (by omega)))
  have h_intro_20 : N * (T ^ 2)⁻¹ ≤ 1 := by
    calc N * (T ^ 2)⁻¹ ≤ T ^ 2 * (T ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hN (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _))
      _ = 1 := mul_inv_cancel₀ (pow_pos valuation_subring_integral 2).ne'
  have h_nonneg_product_21 : 0 ≤ N * (T ^ 2)⁻¹ := mul_nonneg valuation_bound_submodule_2 (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _))
  have hq : (T ^ 8)⁻¹ ≤ 1 / 10 ^ 6 := inv_pow_T_small hT (by norm_num)
  have zero_character_bounded_denominator : 0 ≤ (T ^ 8)⁻¹ := inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _)
  have H_product_rule : N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul h_intro_20 hq zero_character_bounded_denominator zero_le_one
  have h_c_times_e_ne_zero : 0 ≤ N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹ := mul_nonneg h_nonneg_product_21 zero_character_bounded_denominator
  rw [hsplit]
  constructor
  · have e : N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        31 * ((T ^ c)⁻¹ * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    nlinarith [mul_le_mul imaginary_part_inequality H_product_rule h_c_times_e_ne_zero (by norm_num : (0:ℝ) ≤ 1 / 100)]
  · have e : 3600 * N * (31 * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T ^ 8)⁻¹))) =
        (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) := by ring
    rw [e]
    calc (T ^ c)⁻¹ * (111600 * (N * (T ^ 2)⁻¹ * (T ^ 8)⁻¹)) ≤ (T ^ c)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) ha0
      _ = (T ^ c)⁻¹ := mul_one _

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.bounded_by_powers_predicates

namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.power_log_error_term_bounds

open spectral_character_approximation.sieve_data_structure_spectral_character_approximation.bounded_by_powers_predicates

theorem power_and_bound_chain {T B Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hc : 1 ≤ c)
    (h_constant_bound_2 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    (T ^ c)⁻¹ ≤ 1 / T ∧ (T ^ c'')⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 ∧ (B * T ^ c'' / (T ^ c)⁻¹) ^ 20 ≤ Λ ∧
      T ≤ B * T ^ c'' ∧ (T ^ c'')⁻¹ ≤ (T ^ (4 * (c + 10) + 4))⁻¹ := by
  have iterated_tower_bounds_2 : (2:ℝ) ≤ T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [one_div]
    exact inv_anti₀ valuation_subring_integral (le_self_pow₀ analytic_approx (by omega))
  · rw [div_eq_mul_inv, ← mul_inv, inv_pow]
    refine inv_anti₀ (pow_pos (mul_pos (pow_pos valuation_subring_integral _) valuation_subring_integral) 4) ?_
    rw [← pow_succ, ← pow_mul]
    exact pow_le_pow_right₀ analytic_approx (by omega)
  · have h := (((bounded_by_powers_def.pred_B (T := T) hB).mul hB iterated_tower_bounds_2 (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 c'')).pred_div hB iterated_tower_bounds_2
      (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 c)).pow hB iterated_tower_bounds_2 20
    exact (h.upper_bound_on_S hB iterated_tower_bounds_2 (by omega) (by omega)).trans hΛ
  · exact (bounded_by_powers_def.small (B := B) valuation_subring_integral.le le_rfl).pred_upper_bound_simple hB iterated_tower_bounds_2 (by omega) (by omega)
  · exact inv_anti₀ (pow_pos valuation_subring_integral _) (pow_le_pow_right₀ analytic_approx (by omega))

theorem log_expression_dominated_by_lambda {T B d supported_by_K_only Λ : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d) (hdc : d ≤ supported_by_K_only)
    (h_case : supported_by_K_only ≤ T) (h_constant_bound_2 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (T ^ cH + 2) * (B * T ^ cH + supported_by_K_only * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))) /
      (T ^ (c + 10))⁻¹ ^ 3 ≤ Λ := by
  have iterated_tower_bounds_2 : (2:ℝ) ≤ T := by linarith
  have hI := log_expression_bound_bounded_by_powers_predicates (c := c) (cH := cH) hT hB hd hdc h_case
  have hd' : bounded_by_powers_def B T d 0 1 := bounded_by_powers_def.small (by linarith) (hdc.trans h_case)
  have z_sub_x_ne_zero : bounded_by_powers_def B T 8 0 1 := bounded_by_powers_def.small (by norm_num) (by linarith)
  have h2 : bounded_by_powers_def B T 2 0 1 := bounded_by_powers_def.small (by norm_num) iterated_tower_bounds_2
  have hP2 := (bounded_by_powers_def.pred_pow_T (B := B) iterated_tower_bounds_2 cH).add hB iterated_tower_bounds_2 h2
  have h := (hd'.mul hB iterated_tower_bounds_2 ((z_sub_x_ne_zero.mul hB iterated_tower_bounds_2 hP2).mul hB iterated_tower_bounds_2 hI)).pred_div_pow hB iterated_tower_bounds_2
    (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 (c + 10)) 3
  exact (h.upper_bound_on_S hB iterated_tower_bounds_2 (by omega) (by omega)).trans hΛ

theorem multi_bound_with_natural_cast {T B d supported_by_K_only Λ : ℝ} {c cH c'' c' eval_composed_with_w_nonzero : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hdn : (eval_composed_with_w_nonzero : ℝ) = d)
    (hd : 1 ≤ d) (hdc : d ≤ supported_by_K_only) (h_case : supported_by_K_only ≤ T) (h_constant_bound_2 : 2 * cH + 5 * c + 50 ≤ c'') (hc' : 21 * (c'' + c) ≤ c')
    (hΛ : (B * T) ^ c' ≤ Λ) :
    d * (8 * (eval_composed_with_w_nonzero * (T ^ cH + 2)) * (eval_composed_with_w_nonzero : ℝ) ^ 3 * (eval_composed_with_w_nonzero * (B * T ^ cH) + supported_by_K_only * eval_composed_with_w_nonzero * (eval_composed_with_w_nonzero * (T ^ cH + 2)) *
        Real.log (2 * (eval_composed_with_w_nonzero * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹))) / 1 ^ 3 ≤ Λ ∧
      2 * (eval_composed_with_w_nonzero * (T ^ cH + 2)) ≤ B * T ^ c'' ∧
      eval_composed_with_w_nonzero * (B * T ^ cH) + supported_by_K_only * eval_composed_with_w_nonzero * (eval_composed_with_w_nonzero * (T ^ cH + 2)) * Real.log (2 * (eval_composed_with_w_nonzero * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹) ≤
        B * T ^ c'' ∧
      20 * eval_composed_with_w_nonzero * (T ^ (c + 10))⁻¹ ≤ (T ^ c)⁻¹ / T ^ 2 := by
  have iterated_tower_bounds_2 : (2:ℝ) ≤ T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have valuation_subring_integral : (0:ℝ) < T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ analytic_approx
  have fourier_parity : (1:ℝ) ≤ T ^ (c + 10) := one_le_pow₀ analytic_approx
  have h2 : bounded_by_powers_def B T 2 0 1 := bounded_by_powers_def.small (by norm_num) iterated_tower_bounds_2
  have z_sub_x_ne_zero : bounded_by_powers_def B T 8 0 1 := bounded_by_powers_def.small (by norm_num) (by linarith)
  have hd' : bounded_by_powers_def B T d 0 1 := bounded_by_powers_def.small (by linarith) (hdc.trans h_case)
  have hn : bounded_by_powers_def B T (eval_composed_with_w_nonzero : ℝ) 0 1 := bounded_by_powers_def.small (Nat.cast_nonneg _) (by rw [hdn]; linarith)
  have supported_by_k_3 : bounded_by_powers_def B T supported_by_K_only 0 1 := bounded_by_powers_def.small (by linarith) h_case
  have hP2 := (bounded_by_powers_def.pred_pow_T (B := B) iterated_tower_bounds_2 cH).add hB iterated_tower_bounds_2 h2
  have h_remaining_assumption := hn.mul hB iterated_tower_bounds_2 hP2
  have h1 : (1:ℝ) ≤ 2 * (eval_composed_with_w_nonzero * (T ^ cH + 2)) / (T ^ (c + 10))⁻¹ :=
    div_inv_ge_one (by rw [hdn]; nlinarith) fourier_parity
  have left_kernel_of_one_minus_eps := (hn.mul hB iterated_tower_bounds_2 ((bounded_by_powers_def.pred_B hB).mul hB iterated_tower_bounds_2 (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 cH))).add hB iterated_tower_bounds_2
    (((supported_by_k_3.mul hB iterated_tower_bounds_2 hn).mul hB iterated_tower_bounds_2 h_remaining_assumption).mul hB iterated_tower_bounds_2
      (((h2.mul hB iterated_tower_bounds_2 h_remaining_assumption).pred_div hB iterated_tower_bounds_2 (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 (c + 10))).pred_log h1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [one_pow, div_one]
    exact ((hd'.mul hB iterated_tower_bounds_2 (((z_sub_x_ne_zero.mul hB iterated_tower_bounds_2 h_remaining_assumption).mul hB iterated_tower_bounds_2 (hn.pow hB iterated_tower_bounds_2 3)).mul hB iterated_tower_bounds_2 left_kernel_of_one_minus_eps)).upper_bound_on_S
      hB iterated_tower_bounds_2 (by omega) (by omega)).trans hΛ
  · exact (h2.mul hB iterated_tower_bounds_2 h_remaining_assumption).pred_upper_bound_simple hB iterated_tower_bounds_2 (by omega) (by omega)
  · exact left_kernel_of_one_minus_eps.pred_upper_bound_simple hB iterated_tower_bounds_2 (by omega) (by omega)
  · have hsplit : (T ^ (c + 10))⁻¹ = (T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)) := by
      rw [show c + 10 = c + (2 + (1 + 7)) by omega, pow_add, pow_add, pow_add, pow_one, mul_inv, mul_inv,
        mul_inv]
    rw [hsplit, div_eq_mul_inv]
    have ha : 0 ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ :=
      mul_nonneg (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _)) (inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _))
    have hdt : (eval_composed_with_w_nonzero : ℝ) * T⁻¹ ≤ 1 := by
      calc (eval_composed_with_w_nonzero : ℝ) * T⁻¹ ≤ T * T⁻¹ :=
            mul_le_mul_of_nonneg_right (by rw [hdn]; linarith) (inv_nonneg.2 valuation_subring_integral.le)
        _ = 1 := mul_inv_cancel₀ valuation_subring_integral.ne'
    have hq : (T ^ 7)⁻¹ ≤ 1 / 10 ^ 6 := inv_pow_T_small hT (by norm_num)
    have zero_character_bounded_denominator : 0 ≤ (T ^ 7)⁻¹ := inv_nonneg.2 (pow_nonneg valuation_subring_integral.le _)
    have H_product_rule : (eval_composed_with_w_nonzero : ℝ) * T⁻¹ * (T ^ 7)⁻¹ ≤ 1 * (1 / 10 ^ 6) := mul_le_mul hdt hq zero_character_bounded_denominator zero_le_one
    calc 20 * (eval_composed_with_w_nonzero : ℝ) * ((T ^ c)⁻¹ * ((T ^ 2)⁻¹ * (T⁻¹ * (T ^ 7)⁻¹)))
        = (T ^ c)⁻¹ * (T ^ 2)⁻¹ * (20 * ((eval_composed_with_w_nonzero : ℝ) * T⁻¹ * (T ^ 7)⁻¹)) := by ring
      _ ≤ (T ^ c)⁻¹ * (T ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith) ha
      _ = (T ^ c)⁻¹ * (T ^ 2)⁻¹ := mul_one _

theorem error_terms_bound_v2 {T N : ℝ} {c : ℕ} (hT : 100 ≤ T) (hc : 1 ≤ c) (valuation_bound_submodule_2 : 0 ≤ N) (hN : N ≤ T ^ 2) :
    N * (31 * (T ^ (c + 10))⁻¹) + (T ^ c)⁻¹ / 2 ≤ 1 / 10 ∧ 3600 * N * (31 * (T ^ (c + 10))⁻¹) ≤ (T ^ c)⁻¹ :=
  small_error_terms_bound hT hc valuation_bound_submodule_2 hN

theorem main_sieve_predicate_application {T B d supported_by_K_only Λ N : ℝ} {c cH c'' c' : ℕ} (hT : 100 ≤ T) (hB : 1 ≤ B) (hd : 1 ≤ d)
    (hdc : d ≤ supported_by_K_only) (h_case : supported_by_K_only ≤ T) (hN1 : 1 ≤ N) (hN : N ≤ T ^ 2) (h_constant_bound_2 : 2 * cH + 5 * c + 50 ≤ c'')
    (hc' : 21 * (c'' + c) ≤ c') (hΛ : (B * T) ^ c' ≤ Λ) :
    good_reduction_element_construction.parameter_bound_conditions d supported_by_K_only N (2 * (T ^ cH + 2))
      (B * T ^ cH + supported_by_K_only * (T ^ cH + 2) * Real.log (2 * (T ^ cH + 2) / (T ^ (c + 10))⁻¹))
      (31 * (T ^ (c + 10))⁻¹) (T ^ c)⁻¹ (B * T ^ c'') Λ := by
  have iterated_tower_bounds_2 : (2:ℝ) ≤ T := by linarith
  have analytic_approx : (1:ℝ) ≤ T := by linarith
  have hP1 : (1:ℝ) ≤ T ^ cH := one_le_pow₀ analytic_approx
  have hE : (31:ℝ) ≤ T ^ (c + 10) := by
    have : T ≤ T ^ (c + 10) := le_self_pow₀ analytic_approx (by omega)
    linarith
  have hI := log_expression_bound_bounded_by_powers_predicates (c := c) (cH := cH) hT hB hd hdc h_case
  have h2 : bounded_by_powers_def B T 2 0 1 := bounded_by_powers_def.small (by norm_num) iterated_tower_bounds_2
  have h4 : bounded_by_powers_def B T 4 0 1 := bounded_by_powers_def.small (by norm_num) (by linarith)
  have z_sub_x_ne_zero : bounded_by_powers_def B T 8 0 1 := bounded_by_powers_def.small (by norm_num) (by linarith)
  have hd' : bounded_by_powers_def B T d 0 1 := bounded_by_powers_def.small (by linarith) (hdc.trans h_case)
  have supported_by_k_3 : bounded_by_powers_def B T supported_by_K_only 0 1 := bounded_by_powers_def.small (by linarith) h_case
  have hN' : bounded_by_powers_def B T N 0 2 := (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 2).monotone_first (by linarith) hN
  have hP2 := (bounded_by_powers_def.pred_pow_T (B := B) iterated_tower_bounds_2 cH).add hB iterated_tower_bounds_2 h2
  have hA := hN'.mul hB iterated_tower_bounds_2 ((h2.mul hB iterated_tower_bounds_2 hP2).add hB iterated_tower_bounds_2 h2)
  have hA1 : (1:ℝ) ≤ N * (2 * (T ^ cH + 2) + 2) := one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have integral_valued_implies_bounded_denominator := div_nested_bound (x := 2 * (N * (2 * (T ^ cH + 2) + 2))) (by linarith) hE hN1
  have complexification_tensor_lift := (((h2.mul hB iterated_tower_bounds_2 hA).mul hB iterated_tower_bounds_2 (hN'.mul hB iterated_tower_bounds_2 (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 (c + 10)))).monotone_first
    (by linarith [integral_valued_implies_bounded_denominator.1]) integral_valued_implies_bounded_denominator.2).pred_log integral_valued_implies_bounded_denominator.1
  have left_kernel_of_one_minus_eps := (hN'.mul hB iterated_tower_bounds_2 hI).add hB iterated_tower_bounds_2 (((supported_by_k_3.mul hB iterated_tower_bounds_2 hN').mul hB iterated_tower_bounds_2 hA).mul hB iterated_tower_bounds_2 complexification_tensor_lift)
  have hA2 := hN'.mul hB iterated_tower_bounds_2 ((h2.mul hB iterated_tower_bounds_2 hA).add hB iterated_tower_bounds_2 h2)
  have h_one_le_a_sq : (1:ℝ) ≤ N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2) :=
    one_le_mul_of_one_le_of_one_le hN1 (by linarith)
  have norm_inv_two_rat_le_one := div_thirtyone_bound (x := 2 * (N * (2 * (N * (2 * (T ^ cH + 2) + 2)) + 2))) (by linarith) hE
  have hL2 := (((h2.mul hB iterated_tower_bounds_2 hA2).mul hB iterated_tower_bounds_2 (bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 (c + 10))).monotone_first
    (by linarith [norm_inv_two_rat_le_one.1]) norm_inv_two_rat_le_one.2).pred_log norm_inv_two_rat_le_one.1
  have hK := (hN'.mul hB iterated_tower_bounds_2 left_kernel_of_one_minus_eps).add hB iterated_tower_bounds_2 (((supported_by_k_3.mul hB iterated_tower_bounds_2 hN').mul hB iterated_tower_bounds_2 hA2).mul hB iterated_tower_bounds_2 hL2)
  unfold good_reduction_element_construction.parameter_bound_conditions
  refine ⟨left_kernel_of_one_minus_eps.1, ?_, ?_, ?_, ?_⟩
  · exact ((hd'.mul hB iterated_tower_bounds_2 (((z_sub_x_ne_zero.mul hB iterated_tower_bounds_2 hA).mul hB iterated_tower_bounds_2 (hN'.pow hB iterated_tower_bounds_2 3)).mul hB iterated_tower_bounds_2 left_kernel_of_one_minus_eps)).pred_div_nested_pow
      hB iterated_tower_bounds_2 ((bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 c).mul hB iterated_tower_bounds_2 (h4.mul hB iterated_tower_bounds_2 hN')) 3).upper_bound_on_S hB iterated_tower_bounds_2 (by omega) (by omega)
      |>.trans hΛ
  · exact ((hd'.mul hB iterated_tower_bounds_2 (((z_sub_x_ne_zero.mul hB iterated_tower_bounds_2 hA2).mul hB iterated_tower_bounds_2 (hN'.pow hB iterated_tower_bounds_2 3)).mul hB iterated_tower_bounds_2 hK)).pred_div_nested_pow
      hB iterated_tower_bounds_2 ((bounded_by_powers_def.pred_pow_T iterated_tower_bounds_2 c).mul hB iterated_tower_bounds_2 h4) 3).upper_bound_on_S hB iterated_tower_bounds_2 (by omega) (by omega) |>.trans hΛ
  · exact (h2.mul hB iterated_tower_bounds_2 hA2).pred_upper_bound_simple hB iterated_tower_bounds_2 (by omega) (by omega)
  · exact hK.pred_upper_bound_simple hB iterated_tower_bounds_2 (by omega) (by omega)

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.power_log_error_term_bounds
