module
public import Proofs.valuation_height_bounds_13
public import Proofs.prime_gap_resultant_bound
public import Mathlib.Algebra.CubicDiscriminant

@[expose] public section

namespace valuation_height_bounds_4

open Real Polynomial diophantine_approximation_height_bounds NumberField

def no_three_consecutive_special_primes (E X₀ : ℕ) : Prop :=
  ∀ x : ℝ, (X₀ : ℝ) ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ (1 / ((E : ℝ) + 1)) →
      ¬ (squarefree_2 (m₁ : ℤ) ∧ squarefree_2 (m₂ : ℤ) ∧ squarefree_2 (m₃ : ℤ))

def threshold_bound_valuation_height_bounds_5 (M : ℕ → ℕ → ℕ) : ℕ := 16 * M 3 3 + 15

def exponential_bound_valuation_height_bounds_5 (M : ℕ → ℕ → ℕ) : ℕ := 2 ^ 16 * 3 ^ (8 * M 3 3)

private lemma smooth_mul_closed {x y : ℤ} (hx : squarefree_2 x) (hy : squarefree_2 y) :
    squarefree_2 (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma radix_one_le (m : ℕ) : 1 ≤ radical_diophantine_approximation_height_bounds m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma radical_squared_bound {x : ℤ} (hx0 : x ≠ 0) (hx : squarefree_2 x) :
    radical_diophantine_approximation_height_bounds x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold radical_diophantine_approximation_height_bounds
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private noncomputable def cubic_to_polynomial (a b : ℤ) : ℤ[X] := (⟨1, a + b, a * b, 0⟩ : Cubic ℤ).toPoly

private lemma cubic_poly_nat_degree (a b : ℤ) : (cubic_to_polynomial a b).natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero one_ne_zero

private lemma cubic_poly_eval (a b m : ℤ) : (cubic_to_polynomial a b).eval m = m * (m + a) * (m + b) := by
  simp [cubic_to_polynomial, Cubic.toPoly]
  ring

private lemma eval_at_one_eq_eval (f : ℤ[X]) (m : ℤ) : homogenized_polynomial_value f m 1 = f.eval m := by
  rw [homogenized_polynomial_value, eval_eq_sum_range]
  simp

private lemma cubic_poly_separable {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    ((cubic_to_polynomial a b).map (Int.castRingHom ℚ)).Separable := by
  have h : (cubic_to_polynomial a b).map (Int.castRingHom ℚ) =
      ∏ i : Fin 3, (X - C (![0, -(a : ℚ), -(b : ℚ)] i)) := by
    simp [cubic_to_polynomial, Cubic.toPoly, Fin.prod_univ_three]
    ring
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  rw [h, separable_prod_X_sub_C_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private lemma cubic_poly_coeff_bound {a b : ℤ} (ha : 0 < a) (hab : a < b) (i : ℕ) :
    |(cubic_to_polynomial a b).coeff i| ≤ 2 * b ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  rcases i with _ | _ | _ | _ | i
  · rw [cubic_to_polynomial, Cubic.coeff_eq_d]
    simp
    positivity
  · rw [cubic_to_polynomial, Cubic.coeff_eq_c]
    dsimp only
    rw [abs_of_pos (mul_pos ha (by omega))]
    nlinarith
  · rw [cubic_to_polynomial, Cubic.coeff_eq_b]
    dsimp only
    rw [abs_of_pos (by omega)]
    nlinarith
  · rw [cubic_to_polynomial, Cubic.coeff_eq_a]
    simp
    nlinarith
  · rw [cubic_to_polynomial, Cubic.coeff_eq_zero (by omega)]
    simp
    positivity

theorem main_existence_valuation_height_bounds_5 {M : ℕ → ℕ → ℕ} (h : resultant_height_bound_explicit M) :
    no_three_consecutive_special_primes (threshold_bound_valuation_height_bounds_5 M) (exponential_bound_valuation_height_bounds_5 M) := by
  intro x hx m₁ m₂ m₃ hx1 h12 h23 h3 ⟨p1, p2, two_pow_le_ack_three⟩
  set A : ℕ := M 3 3 with ha_def_2
  have hE : ((threshold_bound_valuation_height_bounds_5 M : ℕ) : ℝ) + 1 = 16 * ((A : ℝ) + 1) := by
    simp only [threshold_bound_valuation_height_bounds_5, ha_def_2]
    push_cast
    ring
  set η : ℝ := 1 / ((threshold_bound_valuation_height_bounds_5 M : ℝ) + 1) with hη
  have h_poly_coeff_nonneg : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have h_cc_nonzero : 0 < η := by rw [hη, hE]; positivity
  have h_eta_scale : η * (16 * ((A : ℝ) + 1)) = 1 := by rw [hη, hE]; field_simp
  have eta_le_one_2 : η ≤ 1 := by nlinarith
  have eta_sq_eq_sum : (A : ℝ) * η ≤ 1 / 16 := by nlinarith
  have h_log_two_nonneg : 0 < log 2 := log_pos (by norm_num)
  have h_log2_le_log3 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have h_log_height_nonneg_4 : 0 < exponential_bound_valuation_height_bounds_5 M := by unfold exponential_bound_valuation_height_bounds_5; positivity
  have hX1 : (1 : ℝ) ≤ exponential_bound_valuation_height_bounds_5 M := by exact_mod_cast h_log_height_nonneg_4
  have h_log_x_ge_one : log (exponential_bound_valuation_height_bounds_5 M : ℝ) = 16 * log 2 + 8 * A * log 3 := by
    simp only [exponential_bound_valuation_height_bounds_5, ha_def_2]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow,
      log_pow]
    push_cast
    ring
  have hx0 : 0 < x := by linarith
  have h_one_le_x : 1 ≤ x := by linarith
  set t : ℝ := (m₁ : ℝ) with ht
  have height_eq_one_when_in_ring : 1 ≤ t := by linarith
  have hm₁ : 0 < m₁ := by exact_mod_cast (show (0 : ℝ) < m₁ by linarith)
  have comp_eq_2 : (m₁ : ℝ) < m₂ := by exact_mod_cast h12
  have sub_le_2 : (m₂ : ℝ) < m₃ := by exact_mod_cast h23
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ η := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ one_le_rpow h_one_le_x h_cc_nonzero.le
  have hyx : y ≤ x := by
    have := rpow_le_rpow_of_exponent_le h_one_le_x eta_le_one_2
    rwa [rpow_one, ← hy] at this
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (m₂ : ℤ) - m₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (m₃ : ℤ) - m₁ := ⟨_, rfl⟩
  have ha0 : 0 < a := by omega
  have hab : a < b := by omega
  have hby : (b : ℝ) ≤ y := by
    rw [hb]
    push_cast
    linarith
  set H : ℕ := 2 * (m₃ - m₁) ^ 2 with h_height_def
  have h_second_component_16 : (H : ℤ) = 2 * b ^ 2 := by
    rw [h_height_def, hb]
    push_cast [Nat.cast_sub (show m₁ ≤ m₃ by omega)]
    ring
  have h_coeff_vanishes_3 : 2 ≤ H := by rw [h_height_def]; nlinarith [show 1 ≤ m₃ - m₁ by omega]
  have h_elimination_bound : (H : ℝ) ≤ 2 * y ^ 2 := by
    have h_bounded_height_struct_2 : (H : ℝ) = 2 * (b : ℝ) ^ 2 := by exact_mod_cast h_second_component_16
    have corollary_Q : (0 : ℝ) ≤ b := by exact_mod_cast (show (0 : ℤ) ≤ b by omega)
    rw [h_bounded_height_struct_2]
    nlinarith
  have h_alg_indep_apply : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hN : 1 * homogenized_polynomial_value (cubic_to_polynomial a b) m₁ 1 = ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    rw [one_mul, eval_at_one_eq_eval, cubic_poly_eval, ha, hb]
    push_cast
    ring
  have valuation_bound_submodule_2 : m₁ * m₂ * m₃ ≠ 0 := (Nat.mul_pos (Nat.mul_pos hm₁ (by omega)) (by omega)).ne'
  have key := h (cubic_to_polynomial a b) (cubic_poly_separable ha0 hab) H 3 h_coeff_vanishes_3
    (fun i => h_second_component_16 ▸ cubic_poly_coeff_bound ha0 hab i) m₁ 1 isCoprime_one_right
    (by rw [hN]; exact_mod_cast valuation_bound_submodule_2)
  rw [hN, Int.natAbs_natCast, cubic_poly_nat_degree] at key
  have hmax : max |((m₁ : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = t := by
    simp only [Int.cast_natCast, Int.cast_one, abs_one]
    rw [abs_of_pos (by linarith), max_eq_left height_eq_one_when_in_ring]
  rw [hmax, show ((3 : ℕ) : ℝ) - 1 - 1 / ((3 : ℕ) + 1) = 7 / 4 by norm_num] at key
  set R : ℝ := (radical_diophantine_approximation_height_bounds (m₁ * m₂ * m₃) : ℝ) with hR
  have hR1 : 1 ≤ R := by
    have := radix_one_le (m₁ * m₂ * m₃)
    rw [hR]
    exact_mod_cast this
  have house_pow_le_pow_house : squarefree_2 ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    push_cast
    exact smooth_mul_closed (smooth_mul_closed p1 p2) two_pow_le_ack_three
  have hsq := radical_squared_bound (by exact_mod_cast valuation_bound_submodule_2) house_pow_le_pow_house
  rw [Int.natAbs_natCast] at hsq
  have hsq_sum : R ^ 2 ≤ t * m₂ * m₃ := by
    rw [hR, ht]
    exact_mod_cast hsq
  have h_common_multiple : (m₃ : ℝ) ≤ 2 * t := by linarith
  have h_pow_le_7 : (m₂ : ℝ) * m₃ ≤ (2 * t) * (2 * t) :=
    mul_le_mul (by linarith) h_common_multiple (by positivity) (by positivity)
  have h_r_le_8d : R ^ 2 ≤ 8 * t ^ 3 := by nlinarith
  set L := log t with hL
  have hxL : log x ≤ L := log_le_log hx0 hx1
  have l_pos : 16 * log 2 + 8 * A * log 3 ≤ L := by
    have := log_le_log (by positivity) hx
    rw [h_log_x_ge_one] at this
    linarith
  have h1 : 7 / 4 * L ≤ A * log H + log R := by
    have := log_le_log (by positivity) key
    rwa [log_rpow (by linarith), log_mul (by positivity) (by positivity), log_pow] at this
  have h3 : log H ≤ log 2 + 2 * (η * log x) := by
    have := log_le_log h_alg_indep_apply h_elimination_bound
    rwa [log_mul (by norm_num) (by positivity), log_pow, hy, log_rpow hx0] at this
  have h2 : A * log H ≤ A * (log 2 + 2 * (η * log x)) := mul_le_mul_of_nonneg_left h3 h_poly_coeff_nonneg
  have h5 : A * (η * log x) ≤ A * (η * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxL h_cc_nonzero.le) h_poly_coeff_nonneg
  have reduction_coordinate_height_dichotomy : 2 * log R ≤ log 8 + 3 * L := by
    have := log_le_log (by positivity) h_r_le_8d
    rwa [log_pow, log_mul (by norm_num) (by positivity), log_pow] at this
  have z_sub_x_ne_zero : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h7 : A * (η * L) ≤ L / 16 := by
    have := mul_le_mul_of_nonneg_right eta_sq_eq_sum (show 0 ≤ L from log_nonneg height_eq_one_when_in_ring)
    linarith only [this]
  have h_sub_ne_zero : A * log 2 ≤ A * log 3 := mul_le_mul_of_nonneg_left h_log2_le_log3 h_poly_coeff_nonneg
  linarith only [h1, h2, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, l_pos, h_log_two_nonneg]

theorem monotonicity_of_bounds {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) :
    threshold_bound_valuation_height_bounds_5 M ≤ threshold_bound_valuation_height_bounds_5 M' ∧
      exponential_bound_valuation_height_bounds_5 M ≤ exponential_bound_valuation_height_bounds_5 M' := by
  have h := hMM' 3 3
  refine ⟨by unfold threshold_bound_valuation_height_bounds_5; omega, ?_⟩
  unfold exponential_bound_valuation_height_bounds_5
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem implies_valuation_height_bounds_5_4 {E X₀ : ℕ}
    (h : no_three_consecutive_special_primes E X₀) : no_three_consecutive_primes_in_short_interval :=
  ⟨1 / ((E : ℝ) + 1), by positivity, X₀, h⟩

end valuation_height_bounds_4
