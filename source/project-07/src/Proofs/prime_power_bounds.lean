module
public import Proofs.orthogonal_decomposition_hypotheses
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.Pair

namespace prime_power_epsilon_bounds

theorem linear_bound_by_prime_power_epsilon {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (k + 1 : ℝ) ≤ (1 + 2 / ε) * ((p : ℝ) ^ k) ^ ε := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have nonvanishing_log_representation : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
  have hL := Real.log_two_gt_d9
  have exp_nilpotent_intertiner : 1 + ε * k * Real.log 2 ≤ ((p : ℝ) ^ k) ^ ε := by
    rw [← Real.rpow_pow_comm hp0.le, ← Real.rpow_natCast, ← Real.rpow_mul hp0.le, Real.rpow_def_of_pos hp0]
    have := Real.add_one_le_exp (Real.log p * (ε * k))
    have hk : (0 : ℝ) ≤ ε * k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation hk]
  have h2 : (0 : ℝ) ≤ 2 / ε := by positivity
  have algebra_map_mem_2 : (0 : ℝ) ≤ ε * k * Real.log 2 := by
    have : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have : (0 : ℝ) < Real.log 2 := by linarith
    positivity
  calc (k + 1 : ℝ) ≤ 1 + 2 / ε * (ε * k * Real.log 2) + ε * k * Real.log 2 + 2 / ε := by
        have : 2 / ε * (ε * k * Real.log 2) = 2 * k * Real.log 2 := by field_simp
        rw [this]
        have : (0 : ℝ) ≤ (k : ℝ) := by positivity
        nlinarith
    _ = (1 + 2 / ε) * (1 + ε * k * Real.log 2) := by ring
    _ ≤ (1 + 2 / ε) * ((p : ℝ) ^ k) ^ ε := by gcongr

theorem linear_bound_by_prime_power_epsilon_simplified {ε : ℝ} {p : ℕ} (h : 2 ≤ (p : ℝ) ^ ε) (k : ℕ) :
    (k + 1 : ℝ) ≤ ((p : ℝ) ^ k) ^ ε := by
  rw [← Real.rpow_pow_comm (Nat.cast_nonneg p)]
  calc (k + 1 : ℝ) = 1 + k * 1 := by ring
    _ ≤ (1 + 1) ^ k := one_add_mul_le_pow (by norm_num) k
    _ = 2 ^ k := by norm_num
    _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h k

theorem prime_bound_from_small_epsilon_power {ε : ℝ} (hε : 0 < ε) {p : ℕ} (h : (p : ℝ) ^ ε < 2) : (p : ℝ) ≤ (2 : ℝ) ^ (1 / ε) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc (p : ℝ) = ((p : ℝ) ^ ε) ^ ε⁻¹ := (Real.rpow_rpow_inv hp hε.ne').symm
    _ ≤ (2 : ℝ) ^ (1 / ε) := by
      rw [one_div]
      exact Real.rpow_le_rpow (by positivity) h.le (by positivity)

theorem count_small_primes_bound {ε : ℝ} (hε : 0 < ε) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    ((s.filter fun p : ℕ => (p : ℝ) ^ ε < 2).card : ℝ) ≤ (2 : ℝ) ^ (1 / ε) := by
  have hsub : (s.filter fun p : ℕ => (p : ℝ) ^ ε < 2) ⊆ Finset.Icc 1 ⌊(2 : ℝ) ^ (1 / ε)⌋₊ := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_Icc]
    exact ⟨(hs p hp.1).one_lt.le, Nat.le_floor (prime_bound_from_small_epsilon_power hε hp.2)⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
  calc ((s.filter fun p : ℕ => (p : ℝ) ^ ε < 2).card : ℝ) ≤ (⌊(2 : ℝ) ^ (1 / ε)⌋₊ : ℝ) := by exact_mod_cast hcard
    _ ≤ (2 : ℝ) ^ (1 / ε) := Nat.floor_le (by positivity)

end prime_power_epsilon_bounds

open prime_power_epsilon_bounds in
theorem divisor_count_bound_holds : prime_power_epsilon_bounds := by
  intro ε hε N hN
  have valuation_bound_submodule_2 : N ≠ 0 := hN.ne'
  set C : ℝ := 1 + 2 / ε with hC
  have spectrum_map_comp : 1 ≤ C := by
    have : 0 ≤ 2 / ε := by positivity
    linarith
  set s := N.primeFactors
  set c : ℕ → ℝ := fun p => if (p : ℝ) ^ ε < 2 then C else 1 with hc
  have hfac : ∀ p ∈ s, ((N.factorization p + 1 : ℕ) : ℝ) ≤ c p * ((p : ℝ) ^ N.factorization p) ^ ε := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    push_cast
    simp only [hc]
    split_ifs with h
    · exact linear_bound_by_prime_power_epsilon hε hpp _
    · rw [one_mul]; exact linear_bound_by_prime_power_epsilon_simplified (not_lt.mp h) _
  have h_exp_bound_4 : (N : ℝ) ^ ε = ∏ p ∈ s, ((p : ℝ) ^ N.factorization p) ^ ε := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
    congr 1
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization valuation_bound_submodule_2]
    push_cast
    rfl
  have prod_place_norm : ∏ p ∈ s, c p = C ^ (s.filter fun p : ℕ => (p : ℝ) ^ ε < 2).card := by
    simp only [hc]
    rw [Finset.prod_ite]
    simp
  calc (N.divisors.card : ℝ) = ∏ p ∈ s, ((N.factorization p + 1 : ℕ) : ℝ) := by
        rw [Nat.card_divisors valuation_bound_submodule_2]; push_cast; rfl
    _ ≤ ∏ p ∈ s, (c p * ((p : ℝ) ^ N.factorization p) ^ ε) := by
        gcongr with p hp
        exact hfac p hp
    _ = (∏ p ∈ s, c p) * (N : ℝ) ^ ε := by rw [Finset.prod_mul_distrib, h_exp_bound_4]
    _ ≤ divisor_bound_exponent_pair_correlation_hypotheses ε * (N : ℝ) ^ ε := by
        gcongr
        rw [prod_place_norm, divisor_bound_exponent_pair_correlation_hypotheses, ← hC, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le spectrum_map_comp
          (count_small_primes_bound hε s (fun p hp => Nat.prime_of_mem_primeFactors hp))

end bounded_height_framework.divisor_bound_lattice_geometry.Pair
