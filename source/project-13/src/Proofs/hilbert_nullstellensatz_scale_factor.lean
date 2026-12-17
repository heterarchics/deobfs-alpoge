import Proofs.filtration_submodule_def
import Proofs.collatz_recursive_bound

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.hilbert_nullstellensatz_core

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

theorem lower_bound_polynomial_expression (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem ceil_ratio_closed_form (k s : ℕ) (hk : 1 ≤ k) :
    ceil_ratio_k k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold ceil_ratio_k
  rw [formula_hilbert_nullstellensatz_core k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem positive_less_than_one (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : accumulated_bound k s 0 < 1 := by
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
  have log_height_bound : ∀ i ∈ Finset.Ioc 0 s,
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
    refine (Finset.sum_le_sum log_height_bound).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
        Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have h_log_height_bound_2 : base_scale_factor k s ≤ 1 / 2 := by
    rw [formula_hilbert_nullstellensatz_core k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast lower_bound_polynomial_expression k s hk
  have hqs : k_sq_plus_k_hilbert_nullstellensatz_core k * ∑ i ∈ Finset.Ioc 0 s, geometric_decay_term_power_sum_bounds k s i ≤ (k * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ k_sq_plus_k_hilbert_nullstellensatz_core k * (1 / (4 * k_sq_plus_k_hilbert_nullstellensatz_core k) * (k * (inverse_twelve_k_sq k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold accumulated_bound
  linarith

theorem positive_hilbert_nullstellensatz_core_3 (k s : ℕ) (hk : 1 ≤ k) : 0 < base_scale_factor k s := by
  have hX2 := lower_bound_polynomial_expression k s hk
  have h_pos_x : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [formula_hilbert_nullstellensatz_core k s hk]
  exact one_div_pos.mpr h_pos_x

end bounded_height_framework.hilbert_nullstellensatz_core
