module
public import Proofs.lseries_height_regulator

@[expose] public section

namespace valuation_height_bounds_4

open Real Filter

private lemma eventually_log_and_sqrt_log_bounded :
    ∀ᶠ x : ℝ in atTop, log (x + 1) ≤ x / 8 ∧ 2 * √x * log x ≤ x / 8 := by
  have hsq : ∀ᶠ x : ℝ in atTop, ‖log x‖ ≤ 1 / 16 * ‖x ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num)
  have fiber_product_construction : ∀ᶠ x : ℝ in atTop, ‖log x‖ ≤ 1 / 16 * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound (by norm_num)
  have hshift : ∀ᶠ x : ℝ in atTop, ‖log (x + 1)‖ ≤ 1 / 16 * ‖x + 1‖ :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_id).eventually fiber_product_construction
  filter_upwards [hsq, hshift, eventually_ge_atTop (1 : ℝ)] with x h1 h2 hx
  have hx0 : 0 ≤ x := by linarith
  constructor
  · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x + 1)] at h2
    have := le_abs_self (log (x + 1))
    linarith
  · rw [← Real.sqrt_eq_rpow, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg x)] at h1
    have hl := le_abs_self (log x)
    have hs := Real.sqrt_nonneg x
    have hss : √x * √x = x := Real.mul_self_sqrt hx0
    nlinarith

private lemma chebyshev_theta_lower_bound_valuation_height_bounds_5_2 :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ n : ℕ, (n : ℝ) / 4 - b ≤ Chebyshev.theta n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 eventually_log_and_sqrt_log_bounded
  have hmax : 0 ≤ max N 0 := le_max_right _ _
  refine ⟨max N 0 / 4, div_nonneg hmax (by norm_num), fun n => ?_⟩
  rcases le_or_gt N n with h | h
  · obtain ⟨h1, h2⟩ := hN n h
    have ht := Chebyshev.theta_ge n
    have nonvanishing_log_representation := Real.log_two_gt_d9
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  · have := Chebyshev.theta_nonneg (n : ℝ)
    have : N ≤ max N 0 := le_max_left _ _
    linarith

theorem bounded_prime_not_dividing_valuation_height_bounds_5_2 : bounded_prime_not_dividing_valuation_height_bounds_5_3 := by
  obtain ⟨b, hb, hθ⟩ := chebyshev_theta_lower_bound_valuation_height_bounds_5_2
  have h_log_two_nonneg : 0 < log 2 := log_pos one_lt_two
  refine ⟨4 + (4 * b + 1) / log 2, fun M hM => ?_⟩
  have hex : ∃ p, p.Prime ∧ ¬ p ∣ M := by
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (M + 1)
    exact ⟨p, hpp, fun h => by have := Nat.le_of_dvd (by omega) h; omega⟩
  classical
  obtain ⟨ring_equiv_mul_div_identity, w_bound⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, ring_equiv_mul_div_identity, w_bound, ?_⟩
  set l := Nat.find hex with hl
  have linear_le_tower := ring_equiv_mul_div_identity.two_le
  have hdvd : primorial (l - 1) ∣ M := by
    rw [primorial_eq_prod_primesLE]
    refine Finset.prod_primes_dvd M (fun p hp => (Nat.prime_of_mem_primesLE hp).prime)
      (fun p hp => ?_)
    have intertwining_structured_decomposition_partition_3 : p < l := by have := Nat.le_of_mem_primesLE hp; omega
    have := Nat.find_min hex intertwining_structured_decomposition_partition_3
    by_contra hn
    exact this ⟨Nat.prime_of_mem_primesLE hp, hn⟩
  have hle : (primorial (l - 1) : ℝ) ≤ M := by
    exact_mod_cast Nat.le_of_dvd (by omega) hdvd
  have sum_in_module : Chebyshev.theta ((l - 1 : ℕ) : ℝ) ≤ log M := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    exact log_le_log (by exact_mod_cast primorial_pos _) hle
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbound := hθ (l - 1)
  rw [hcast] at hbound sum_in_module
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_log_nonneg_2 : 0 ≤ log M := log_nonneg hM1
  have log_two_m_eq : log M ≤ log (2 * M) := log_le_log (by linarith) (by linarith)
  have log_two_le_2 : log 2 ≤ log (2 * M) := log_le_log (by norm_num) (by linarith)
  have v_le_bound_expr : (4 * b + 1) / log 2 * log 2 ≤ (4 * b + 1) / log 2 * log (2 * M) :=
    mul_le_mul_of_nonneg_left log_two_le_2 (div_nonneg (by linarith) h_log_two_nonneg.le)
  rw [div_mul_cancel₀ _ h_log_two_nonneg.ne'] at v_le_bound_expr
  have exp_nilpotent_intertiner : (4 + (4 * b + 1) / log 2) * log (2 * M) =
      4 * log (2 * M) + (4 * b + 1) / log 2 * log (2 * M) := by ring
  linarith

end valuation_height_bounds_4
