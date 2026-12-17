import Proofs.assignment_weight_existence
import Proofs.collatz_recursive_bound

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core

theorem nat_lt_two_pow_hilbert_nullstellensatz_core_2 (k : ℕ) : k < 2 ^ k := Nat.lt_two_pow_self

theorem nat_sq_le_two_pow : ∀ k : ℕ, k * k ≤ 2 * 2 ^ k
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | k + 4 => by
    have ih := nat_sq_le_two_pow (k + 3)
    rw [pow_succ]
    nlinarith

theorem exp_bound_tower (k a b : ℕ) (hk : 1 ≤ k) (ha : a ≤ 1024 * (2 ^ k) ^ 3)
    (hb : b ≤ 1024 * (2 ^ k) ^ 6) : a * 3 ^ (k * k) + b < 2 ^ 2 ^ (k + 4) := by
  have exists_lift_with_decomposition : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have degree_le_x := nat_sq_le_two_pow k
  have hP : 3 ^ (k * k) ≤ 2 ^ (4 * 2 ^ k) := by
    calc 3 ^ (k * k) ≤ 4 ^ (k * k) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (2 * (k * k)) := by rw [show (4:ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_decomp_4 : (2 ^ k) ^ 3 ≤ 2 ^ (4 * 2 ^ k) := by
    calc (2 ^ k) ^ 3 ≤ (2 ^ 2 ^ k) ^ 3 := Nat.pow_le_pow_left (nat_lt_two_pow_hilbert_nullstellensatz_core_2 _).le _
      _ = 2 ^ (2 ^ k * 3) := by rw [pow_mul]
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hY : 256 ≤ 2 ^ (4 * 2 ^ k) := by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ (4 * 2 ^ k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : 2 ^ 2 ^ (k + 4) = (2 ^ (4 * 2 ^ k)) ^ 4 := by
    rw [← pow_mul]; congr 1; rw [pow_add]; ring
  rw [hL]
  set Y := 2 ^ (4 * 2 ^ k) with h_y_def_4
  set w := 2 ^ k with hw
  have h1 : a * 3 ^ (k * k) ≤ 1024 * Y ^ 2 := by
    calc a * 3 ^ (k * k) ≤ (1024 * w ^ 3) * Y := Nat.mul_le_mul ha hP
      _ ≤ (1024 * Y) * Y := Nat.mul_le_mul (Nat.mul_le_mul le_rfl h_decomp_4) le_rfl
      _ = 1024 * Y ^ 2 := by ring
  have h2 : b ≤ 1024 * Y ^ 2 := by
    calc b ≤ 1024 * w ^ 6 := hb
      _ = 1024 * (w ^ 3) ^ 2 := by ring
      _ ≤ 1024 * Y ^ 2 := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h_decomp_4 2)
  have h3 : 2048 * Y ^ 2 < Y ^ 4 := by
    have h4 : 65536 ≤ Y ^ 2 := by nlinarith
    have : Y ^ 4 = Y ^ 2 * Y ^ 2 := by ring
    rw [this]; nlinarith
  linarith

theorem formula_hilbert_nullstellensatz_core (k s : ℕ) (hk : 1 ≤ k) :
    base_scale_factor k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have transition_matrix_existence : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : inverse_twelve_k_sq k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold inverse_twelve_k_sq; field_simp
  unfold base_scale_factor geometric_decay_term_power_sum_bounds k_sq_plus_k_hilbert_nullstellensatz_core
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold inverse_twelve_k_sq
  push_cast
  field_simp
  ring

theorem denominator_bounded_by_exponential (k s : ℕ) (hs : s ≤ k) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
  have hw := (nat_lt_two_pow_hilbert_nullstellensatz_core_2 k).le
  have h4 : k ^ 4 ≤ 2 ^ (4 * k) := by
    calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
      _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
  have h2 : k ^ 2 + k ≤ 2 ^ (2 * k + 1) := by
    have ha : k ^ 2 ≤ 2 ^ (2 * k) := by
      calc k ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb : k ≤ 2 ^ (2 * k) := hw.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    calc k ^ 2 + k ≤ 2 * 2 ^ (2 * k) := by omega
      _ = 2 ^ (2 * k + 1) := by rw [pow_succ]; ring
  have h12 : 12 * k ^ 4 ≤ 2 ^ (4 * k + 4) := by
    calc 12 * k ^ 4 ≤ 16 * 2 ^ (4 * k) := by omega
      _ = 2 ^ (4 * k + 4) := by rw [pow_add]; ring
  have comp_eq_x : (12 * k ^ 4) ^ (s - 1) ≤ 2 ^ ((4 * k + 4) * k) := by
    rw [pow_mul]
    calc (12 * k ^ 4) ^ (s - 1) ≤ (2 ^ (4 * k + 4)) ^ (s - 1) := Nat.pow_le_pow_left h12 _
      _ ≤ (2 ^ (4 * k + 4)) ^ k := Nat.pow_le_pow_right (by positivity) (by omega)
  calc 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)
      ≤ 2 ^ 10 * 2 ^ (4 * k) * 2 ^ (2 * k + 1) * 2 ^ ((4 * k + 4) * k) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) h4) h2) comp_eq_x
    _ = 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
        rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring

theorem denominator_at_least_two (k s : ℕ) (hk : 1 ≤ k) : 2 ≤ 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem ceil_ratio_closed_form (k s : ℕ) (hk : 1 ≤ k) :
    ceil_ratio_k k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold ceil_ratio_k
  rw [formula_hilbert_nullstellensatz_core k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem bound_hilbert_nullstellensatz_core_2 (d n k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    block_count_with_ceil d n k s ≤ 2 ^ ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k)) := by
  have h1 : block_count_with_ceil d n k s ≤ recursive_bound (k * k) (ceil_ratio_k k s) :=
    fiber_nonempty_under_nonvanishing.1 (n * d) (k * k) (ceil_ratio_k k s) (ceil_ratio_k k s) (Nat.mul_le_mul hn hd) le_rfl
  have h2 := fiber_nonempty_under_nonvanishing.2 (k * k) (ceil_ratio_k k s)
  have hX := denominator_bounded_by_exponential k s hs
  have hw := (nat_lt_two_pow_hilbert_nullstellensatz_core_2 k).le
  have h3 : 8 * ceil_ratio_k k s + 8 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) := by
    rw [ceil_ratio_closed_form k s hk]
    have hA : k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; exact Nat.mul_le_mul hw hX
    have h_a_plus_two_ge_one : 1 ≤ 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := Nat.one_le_two_pow
    have hE : 2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4) = 16 * 2 ^ (k + (4 * k ^ 2 + 10 * k + 11)) := by
      rw [pow_add]; ring
    omega
  calc block_count_with_ceil d n k s ≤ (8 * ceil_ratio_k k s + 8) ^ 3 ^ (k * k) := h1.trans h2
    _ ≤ (2 ^ (k + (4 * k ^ 2 + 10 * k + 11) + 4)) ^ 3 ^ (k * k) := Nat.pow_le_pow_left h3 _
    _ = _ := by rw [← pow_mul]

theorem accumulated_bound_less_than_one (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : accumulated_bound k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have transition_matrix_existence : (0 : ℝ) < k := by linarith
  have hq : 0 < k_sq_plus_k_hilbert_nullstellensatz_core k := by unfold k_sq_plus_k_hilbert_nullstellensatz_core; positivity
  have hasFDeriv_re_of_hasDerivAt : inverse_twelve_k_sq k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold inverse_twelve_k_sq; field_simp
  have hr0 : 0 ≤ inverse_twelve_k_sq k / (k : ℝ) ^ 2 := by rw [hasFDeriv_re_of_hasDerivAt]; positivity
  have tk_plus_one_le : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : inverse_twelve_k_sq k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [hasFDeriv_re_of_hasDerivAt, div_le_one (by positivity)]; linarith
  have h_ker_finrank_eq : (k : ℝ) * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [hasFDeriv_re_of_hasDerivAt, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have log_height_bound_2 : ∀ i ∈ Finset.Ioc 0 s,
      geometric_decay_term_power_sum_bounds k s i ≤ 1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) * (inverse_twelve_k_sq k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold geometric_decay_term_power_sum_bounds
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, geometric_decay_term_power_sum_bounds k s i ≤ 1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) * (k * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum log_height_bound_2).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc, Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have h_log_height_bound_3 : base_scale_factor k s ≤ 1 / 2 := by
    rw [formula_hilbert_nullstellensatz_core k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast denominator_at_least_two k s hk
  have hqs : k_sq_plus_k_hilbert_nullstellensatz_core k * ∑ i ∈ Finset.Ioc 0 s, geometric_decay_term_power_sum_bounds k s i ≤ (k * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ k_sq_plus_k_hilbert_nullstellensatz_core k * (1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) * (k * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold accumulated_bound
  linarith

theorem bound_hilbert_nullstellensatz_core_3 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    growth_factor_expr k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
  have transition_matrix_existence : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * inverse_twelve_k_sq k) = 4 * (k : ℝ) ^ 4 := by unfold inverse_twelve_k_sq; field_simp; ring
  have hc : geometric_decay_term_power_sum_bounds k s 1 * inverse_twelve_k_sq k = 20 * (k : ℝ) ^ 2 * base_scale_factor k s := by unfold base_scale_factor; field_simp
  have h_pos_x : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    have := denominator_at_least_two k s hk
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  unfold growth_factor_expr
  rw [he, hc, formula_hilbert_nullstellensatz_core k s hk]
  have h1 : (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) /
      (20 * (k : ℝ) ^ 2 * (1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ))) =
      (4 * (k : ℝ) ^ 4 + 2) ^ (s + 1) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) /
        (20 * (k : ℝ) ^ 2) := by
    field_simp
  rw [h1]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      2 ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := by
    rw [pow_add (2 : ℕ) ((4 * k + 3) * (k + 1))]
    refine Nat.mul_le_mul ?_ (denominator_bounded_by_exponential k s hs)
    have hw := (nat_lt_two_pow_hilbert_nullstellensatz_core_2 k).le
    have h4 : 4 * k ^ 4 + 2 ≤ 2 ^ (4 * k + 3) := by
      have : k ^ 4 ≤ 2 ^ (4 * k) := by
        calc k ^ 4 ≤ (2 ^ k) ^ 4 := Nat.pow_le_pow_left hw 4
          _ = 2 ^ (4 * k) := by rw [← pow_mul, mul_comm]
      have : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
      calc 4 * k ^ 4 + 2 ≤ 8 * 2 ^ (4 * k) := by omega
        _ = 2 ^ (4 * k + 3) := by rw [pow_add]; ring
    rw [pow_mul]
    calc (4 * k ^ 4 + 2) ^ (s + 1) ≤ (2 ^ (4 * k + 3)) ^ (s + 1) := Nat.pow_le_pow_left h4 _
      _ ≤ (2 ^ (4 * k + 3)) ^ (k + 1) := Nat.pow_le_pow_right (by positivity) (by omega)
  exact_mod_cast hN

theorem polynomial_less_than_double_exponential_tower (k : ℕ) (hk : 1 ≤ k) : 4 * k ^ 2 + 10 * k + 11 + 1 < 2 ^ 2 ^ (k + 4) := by
  have h_j_pow_eq_w_pow : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (nat_lt_two_pow_hilbert_nullstellensatz_core_2 k) 6
  have total_scale := Nat.zero_le (k ^ 2)
  have power_p_minus_one_in_closure := Nat.zero_le (k ^ 3)
  have four_vector_interleave := Nat.zero_le (k ^ 4)
  have convexity_bound_2 := Nat.zero_le (k ^ 5)
  have value_preservation := Nat.zero_le (k ^ 6)
  have := exp_bound_tower k 0 (4 * k ^ 2 + 10 * k + 11 + 1) hk (by simp) (by nlinarith)
  simpa using this

theorem poly_exp_lt_tower (k : ℕ) (hk : 1 ≤ k) : (4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k) < 2 ^ 2 ^ (k + 4) := by
  have h_j_pow_eq_w_pow : (k + 1) ^ 6 ≤ (2 ^ k) ^ 6 := Nat.pow_le_pow_left (nat_lt_two_pow_hilbert_nullstellensatz_core_2 k) 6
  have total_scale := Nat.zero_le (k ^ 2)
  have power_p_minus_one_in_closure := Nat.zero_le (k ^ 3)
  have four_vector_interleave := Nat.zero_le (k ^ 4)
  have convexity_bound_2 := Nat.zero_le (k ^ 5)
  have value_preservation := Nat.zero_le (k ^ 6)
  have := exp_bound_tower k 0 ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11) +
    (4 * k ^ 2 + 10 * k + 11 + 1) * ((4 * k ^ 2 + 2 * k + 1) * k)) hk (by simp) (by nlinarith)
  simpa using this

theorem poly_pow3_lt_double_exponential_tower (k : ℕ) (hk : 1 ≤ k) :
    (k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5) * 3 ^ (k * k) < 2 ^ 2 ^ (k + 4) := by
  have h_decomp_4 : (k + 1) ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (nat_lt_two_pow_hilbert_nullstellensatz_core_2 k) 3
  have total_scale := Nat.zero_le (k ^ 2)
  have power_p_minus_one_in_closure := Nat.zero_le (k ^ 3)
  have := exp_bound_tower k ((k + (4 * k ^ 2 + 10 * k + 11) + 4) * (2 * k + 5)) 0 hk (by nlinarith) (by simp)
  simpa using this

theorem linear_plus_exp_lt_double_exponential_tower (k : ℕ) (hk : 1 ≤ k) : 5 * k + 4 + 2 ^ (k + 4) < 2 ^ 2 ^ (k + 4) := by
  have hw := nat_lt_two_pow_hilbert_nullstellensatz_core_2 k
  have pow_k_eq_16 : 2 ^ (k + 4) = 16 * 2 ^ k := by rw [pow_add]; ring
  have h1 : 2 ^ k ≤ (2 ^ k) ^ 6 := Nat.le_self_pow (by norm_num) _
  have := exp_bound_tower k 0 (5 * k + 4 + 2 ^ (k + 4)) hk (by simp) (by rw [pow_k_eq_16]; omega)
  simpa using this

theorem eq_tower (k : ℕ) : (tower_height k : ℝ) = (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by simp [tower_height]

theorem ratio_upper_bound_exponential (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) :
    growth_factor_expr k s s / tower_height k < (base_scale_factor k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) := by
  have hXD := denominator_bounded_by_exponential k s hs
  have h_log_height_bound_3 := formula_hilbert_nullstellensatz_core k s hk
  have E2 := poly_exp_lt_tower k hk
  have hθ : (1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) ≤ base_scale_factor k s / 2 := by
    rw [h_log_height_bound_3, pow_succ, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤ 2 ^ (4 * k ^ 2 + 10 * k + 11) := by
      exact_mod_cast hXD
    linarith
  rw [div_lt_iff₀ (by rw [eq_tower]; positivity)]
  calc growth_factor_expr k s s ≤ (2 : ℝ) ^ ((4 * k + 3) * (k + 1) + (4 * k ^ 2 + 10 * k + 11)) := bound_hilbert_nullstellensatz_core_3 k s hk hs
    _ < ((1 : ℝ) / 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1)) ^ ((4 * k ^ 2 + 2 * k + 1) * k) *
          (2 : ℝ) ^ (2 ^ 2 ^ (k + 4)) := by
        rw [div_pow, one_pow, ← pow_mul, div_mul_eq_mul_div, one_mul, lt_div_iff₀ (by positivity),
          ← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) E2
    _ ≤ (base_scale_factor k s / 2) ^ ((4 * k ^ 2 + 2 * k + 1) * k) * (tower_height k : ℝ) := by
        rw [eq_tower]; gcongr

theorem product_lower_bound_two (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : 2 ≤ base_scale_factor k s * tower_height k := by
  have hXD := denominator_bounded_by_exponential k s hs
  have hX2 := denominator_at_least_two k s hk
  have weighted_finsupp_sum_def := polynomial_less_than_double_exponential_tower k hk
  have h_pos_x : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [formula_hilbert_nullstellensatz_core k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ h_pos_x]
  have hN : 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ tower_height k := by
    calc 2 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
        ≤ 2 * 2 ^ (4 * k ^ 2 + 10 * k + 11) := Nat.mul_le_mul le_rfl hXD
      _ = 2 ^ (4 * k ^ 2 + 10 * k + 11 + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) weighted_finsupp_sum_def.le
  exact_mod_cast hN

theorem polynomial_inequalities_for_k (k : ℕ) (hk : 1 ≤ k) :
    3 * k + 4 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (k + 1) * (2 * k + 2) ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    k + 1 ≤ 12 * k ^ 3 ∧ 3 ≤ k + (4 * k ^ 2 + 10 * k + 11) + 4 ∧
    (4 * k ^ 2 + 2 * k + 1) * k ≤ 12 * k ^ 3 := by
  have h1 : k ≤ k ^ 3 := Nat.le_self_pow (by norm_num) k
  have h2 : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
  refine ⟨by nlinarith, by nlinarith, by omega, by omega, by nlinarith⟩

theorem cubic_le_two_pow_linear (k : ℕ) : 12 * k ^ 3 ≤ 2 ^ (3 * k + 4) := by
  have a : k ^ 3 ≤ 2 ^ (3 * k) := by
    calc k ^ 3 ≤ (2 ^ k) ^ 3 := Nat.pow_le_pow_left (nat_lt_two_pow_hilbert_nullstellensatz_core_2 k).le 3
      _ = 2 ^ (3 * k) := by rw [← pow_mul, mul_comm]
  calc 12 * k ^ 3 ≤ 16 * 2 ^ (3 * k) := by omega
    _ = 2 ^ (3 * k + 4) := by rw [pow_add]; ring

theorem triple_lower_bound_on (k g e : ℕ) (hk : 1 ≤ k) (hg : g ≤ 2 ^ e) (h_ratio_bound_2 : 3 * k + 4 ≤ e)
    (e2_intertwining : (k + 1) * (2 * k + 2) ≤ e) (he : e * (2 * k + 5) < 2 ^ 2 ^ (k + 4)) :
    g < tower_height k ∧ ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ tower_height k ∧
    (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ tower_height k := by
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ e := ⟨_, rfl⟩
  rw [← hH] at hg
  have hHL : H ^ (2 * k + 5) ≤ tower_height k := by
    rw [hH, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) he.le
  have h_cast_ne_zero : e < 2 ^ 2 ^ (k + 4) := by
    have : e ≤ e * (2 * k + 5) := Nat.le_mul_of_pos_right e (by omega)
    omega
  have h_h_ge_eight : 8 ≤ H := by
    rw [hH]
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 12 * k ^ 3 ≤ H := by
    rw [hH]; exact (cubic_le_two_pow_linear k).trans (Nat.pow_le_pow_right (by norm_num) h_ratio_bound_2)
  have from_membership : k + 1 ≤ H := by
    have : k + 1 ≤ 12 * k ^ 3 := (polynomial_inequalities_for_k k hk).2.2.1
    omega
  have transfer_prop_a : (k + 2) ^ (2 * k + 2) ≤ H := by
    have a : k + 2 ≤ 2 ^ (k + 1) := nat_lt_two_pow_hilbert_nullstellensatz_core_2 (k + 1)
    rw [hH]
    calc (k + 2) ^ (2 * k + 2) ≤ (2 ^ (k + 1)) ^ (2 * k + 2) := Nat.pow_le_pow_left a _
      _ = 2 ^ ((k + 1) * (2 * k + 2)) := by rw [← pow_mul]
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) e2_intertwining
  have h_height_lower_bound_2 : H ^ 5 ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · calc g ≤ H := hg
      _ = 2 ^ e := hH
      _ < 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_lt_pow_right (by norm_num) h_cast_ne_zero
  · have a : (k + 1) * ((g + 2) * (k + 1)) + 2 ≤ H * ((H + H) * H) + H :=
      Nat.add_le_add (Nat.mul_le_mul from_membership (Nat.mul_le_mul (Nat.add_le_add hg (by omega)) from_membership)) (by omega)
    have exponential_size_bound : 8 * H ^ 3 ≤ H * H ^ 3 := Nat.mul_le_mul_right _ h_h_ge_eight
    have product_le_exponential : H ≤ H ^ 3 := Nat.le_self_pow (by norm_num) H
    have b : H * ((H + H) * H) + H ≤ H ^ 4 := by
      have e1 : H ^ 4 = H * H ^ 3 := by ring
      have e2 : H * ((H + H) * H) = 2 * H ^ 3 := by ring
      omega
    calc ((k + 1) * ((g + 2) * (k + 1)) + 2) * (12 * k ^ 3) ≤ H ^ 4 * H :=
          Nat.mul_le_mul (a.trans b) h12
      _ = H ^ 5 := by ring
      _ ≤ H ^ (2 * k + 5) := h_height_lower_bound_2
      _ ≤ tower_height k := hHL
  · have index_three : g + 2 ≤ H * H := by
      have : 2 * H ≤ H * H := Nat.mul_le_mul_right _ (by omega)
      omega
    have exponential_size_bound : (g + 2) ^ k ≤ H ^ (2 * k) := by
      calc (g + 2) ^ k ≤ (H * H) ^ k := Nat.pow_le_pow_left index_three k
        _ = H ^ (2 * k) := by ring
    have product_le_exponential : H ≤ H ^ (2 * k) := Nat.le_self_pow (by omega) H
    have card_le_two_pow_threshold : (g + 2) ^ k + 8 ≤ H ^ (2 * k + 1) := by
      have e1 : H ^ (2 * k + 1) = H ^ (2 * k) * H := pow_succ _ _
      have e2 : H ^ (2 * k) * 2 ≤ H ^ (2 * k) * H := Nat.mul_le_mul le_rfl (by omega)
      omega
    calc (k + 2) ^ (2 * k + 2) * ((g + 2) ^ k + 8) ≤ H * H ^ (2 * k + 1) := Nat.mul_le_mul transfer_prop_a card_le_two_pow_threshold
      _ = H ^ (2 * k + 2) := by ring
      _ ≤ H ^ (2 * k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ tower_height k := hHL

theorem triple_bound_on (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : ∀ d n : ℕ, d ≤ k → n ≤ k →
    block_count_with_ceil d n k s < tower_height k ∧
    (k + 1 : ℝ) * Real.log ((block_count_with_ceil d n k s + 2) * (k + 1)) + 2 ≤ inverse_twelve_k_sq k / k * tower_height k ∧
    (k + 2) ^ (2 * k + 2) * ((block_count_with_ceil d n k s + 2) ^ k + 8) ≤ tower_height k := by
  intro d n hd hn
  have hP1 : 1 ≤ 3 ^ (k * k) := Nat.one_le_pow _ _ (by norm_num)
  have hp := polynomial_inequalities_for_k k hk
  have next_witness : k + (4 * k ^ 2 + 10 * k + 11) + 4 ≤ (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) :=
    Nat.le_mul_of_pos_right _ hP1
  have hE : (k + (4 * k ^ 2 + 10 * k + 11) + 4) * 3 ^ (k * k) * (2 * k + 5) < 2 ^ 2 ^ (k + 4) := by
    have := poly_pow3_lt_double_exponential_tower k hk
    rw [mul_right_comm]; exact this
  obtain ⟨h1, h2, h3⟩ := triple_lower_bound_on k (block_count_with_ceil d n k s) _ hk (bound_hilbert_nullstellensatz_core_2 d n k s hk hs hd hn)
    (hp.1.trans next_witness) (hp.2.1.trans next_witness) hE
  refine ⟨h1, ?_, h3⟩
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hx : (0 : ℝ) < ((block_count_with_ceil d n k s : ℝ) + 2) * (k + 1) := by positivity
  have nonvanishing_log_representation := Real.log_le_sub_one_of_pos hx
  have heq : inverse_twelve_k_sq k / k * (tower_height k : ℝ) = (tower_height k : ℝ) / (12 * (k : ℝ) ^ 3) := by
    unfold inverse_twelve_k_sq; field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  have hN' : (((k : ℝ) + 1) * (((block_count_with_ceil d n k s : ℝ) + 2) * (k + 1)) + 2) * (12 * (k : ℝ) ^ 3) ≤ tower_height k := by
    exact_mod_cast h2
  refine le_trans ?_ hN'
  gcongr
  linarith

theorem quadratic_times_k_le_tower_height (k : ℕ) (hk : 1 ≤ k) : (4 * k ^ 2 + 2 * k + 1) * k ≤ tower_height k := by
  have weighted_finsupp_sum_def := polynomial_less_than_double_exponential_tower k hk
  have hp := (polynomial_inequalities_for_k k hk).2.2.2.2
  have h3 := cubic_le_two_pow_linear k
  have house_pow_le_pow_house : 2 ^ (3 * k + 4) ≤ 2 ^ 2 ^ 2 ^ (k + 4) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have : 3 * k + 4 ≤ 4 * k ^ 2 + 10 * k + 11 + 1 := by omega
    omega
  unfold tower_height
  omega

theorem log_times_k_le_over_cubic (k : ℕ) (hk : 1 ≤ k) :
    (k : ℝ) * Real.log (tower_height k) + k * Real.log (k + 1) + 2 ≤ tower_height k / (12 * (k : ℝ) ^ 3) := by
  have hw := nat_lt_two_pow_hilbert_nullstellensatz_core_2 k
  have weight_decomposition_proximity := linear_plus_exp_lt_double_exponential_tower k hk
  have h_k_le_d : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_log_two_nonneg : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have l_pos : (0 : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by positivity
  have tower_height_log_bound : Real.log (tower_height k : ℝ) ≤ ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) := by
    rw [eq_tower, Real.log_pow]
    exact mul_le_of_le_one_right l_pos h_log_two_nonneg.le
  have hlk : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  rw [le_div_iff₀ (by positivity)]
  have hN : (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3) ≤ tower_height k := by
    have h_pow_le_pow_2 := cubic_le_two_pow_linear k
    have hL2 : 2 ≤ 2 ^ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
    have a1 : k * 2 ^ 2 ^ (k + 4) + k * k + 2 ≤ (k + 1) ^ 2 * 2 ^ 2 ^ (k + 4) := by nlinarith
    have a2 : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
      calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hw 2
        _ = 2 ^ (2 * k) := by rw [← pow_mul, mul_comm]
    calc (k * 2 ^ 2 ^ (k + 4) + k * k + 2) * (12 * k ^ 3)
        ≤ (2 ^ (2 * k) * 2 ^ 2 ^ (k + 4)) * 2 ^ (3 * k + 4) :=
          Nat.mul_le_mul (a1.trans (Nat.mul_le_mul a2 le_rfl)) h_pow_le_pow_2
      _ = 2 ^ (5 * k + 4 + 2 ^ (k + 4)) := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ tower_height k := Nat.pow_le_pow_right (by norm_num) weight_decomposition_proximity.le
  have hN' : ((k : ℝ) * ((2 ^ 2 ^ (k + 4) : ℕ) : ℝ) + k * k + 2) * (12 * (k : ℝ) ^ 3) ≤ tower_height k := by
    exact_mod_cast hN
  refine le_trans ?_ hN'
  gcongr

theorem positive_hilbert_nullstellensatz_core_3 (k s : ℕ) (hk : 1 ≤ k) : 0 < base_scale_factor k s := by
  have hX2 := denominator_at_least_two k s hk
  have h_pos_x : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [formula_hilbert_nullstellensatz_core k s hk]
  exact one_div_pos.mpr h_pos_x

theorem parameter_growth_conditions_hold : parameter_growth_conditions := by
  intro k s hk hs
  exact ⟨ratio_upper_bound_exponential k s hk hs, positive_hilbert_nullstellensatz_core_3 k s hk, product_lower_bound_two k s hk hs, accumulated_bound_less_than_one k s hk hs, triple_bound_on k s hk hs, quadratic_times_k_le_tower_height k hk, log_times_k_le_over_cubic k hk⟩

end bounded_height_framework.hilbert_nullstellensatz_core
