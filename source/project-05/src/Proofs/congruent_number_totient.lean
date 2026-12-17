module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private lemma euler_phi_positive_via_radical (m : ℕ) : 0 < radical_diophantine_approximation_height_bounds m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma factorial_dvd_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : radical_diophantine_approximation_height_bounds m ∣ radical_diophantine_approximation_height_bounds n :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono h hn)

private lemma squarefree_times_prime_product_is_congruent_number {m P : ℕ} (hm : 0 < m) (hP : 0 < P)
    (h : ∀ l : ℕ, l.Prime → l ∣ m → ¬ l ^ 2 ∣ m → l ∣ P) : def_kth_power_free 2 (m * P ^ 2) := by
  refine ⟨by positivity, fun l hl hlm => ?_⟩
  by_cases h_root_subfield : l ∣ P
  · exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd h_root_subfield 2) m
  · have hl' : l ∣ m := (hl.dvd_mul.1 hlm).resolve_right fun h' => h_root_subfield (hl.dvd_of_dvd_pow h')
    by_cases hsq : l ^ 2 ∣ m
    · exact Dvd.dvd.mul_right hsq _
    · exact absurd (h l hl hl' hsq) h_root_subfield

theorem hypothesis_and_conclusion_implies_alternative : hypothesis_and_fibonacci_conclusion_implies_alternative := by
  intro term_zudnvw delta_bound_hypothesis hfin
  set P := ∏ p ∈ hfin.toFinset, p
  have hP : 0 < P := Finset.prod_pos fun p hp => (hfin.mem_toFinset.1 hp).1.pos
  obtain ⟨c, hc, hcF⟩ := delta_bound_hypothesis (1 / 4) (by norm_num)
  have key (n : ℕ) (hn : 1 ≤ n) : c ^ 4 * (Nat.fib n : ℝ) ≤ (P : ℝ) ^ 4 := by
    have hm : 0 < Nat.fib n := Nat.fib_pos.2 hn
    have mul_le_mul_right_6 : def_kth_power_free 2 (Nat.fib n * P ^ 2) := squarefree_times_prime_product_is_congruent_number hm hP fun l hl hlm hsq =>
      Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 ⟨hl, n, hlm, hsq⟩)
    have hle : radical_diophantine_approximation_height_bounds (Nat.fib n) ^ 2 ≤ Nat.fib n * P ^ 2 :=
      (Nat.pow_le_pow_left (Nat.le_of_dvd (euler_phi_positive_via_radical _)
        (factorial_dvd_of_dvd (dvd_mul_right _ _) mul_le_mul_right_6.1.ne')) 2).trans (term_zudnvw 2 _ mul_le_mul_right_6)
    have hle' : ((radical_diophantine_approximation_height_bounds (Nat.fib n) : ℕ) : ℝ) ^ 2 ≤ (Nat.fib n : ℝ) * (P : ℝ) ^ 2 := by
      exact_mod_cast hle
    have ideal_restriction_norm_bound := hcF n hn
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at ideal_restriction_norm_bound
    have hx : ((Nat.fib n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = (Nat.fib n : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hm' : (0 : ℝ) < (Nat.fib n : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hm'
    calc (Nat.fib n : ℝ) ^ 2 * (c ^ 4 * Nat.fib n)
        = (c * (Nat.fib n : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 := by rw [mul_pow, hx]; ring
      _ ≤ ((radical_diophantine_approximation_height_bounds (Nat.fib n) : ℕ) : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) ideal_restriction_norm_bound 4
      _ = (((radical_diophantine_approximation_height_bounds (Nat.fib n) : ℕ) : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ ((Nat.fib n : ℝ) * (P : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hle' 2
      _ = (Nat.fib n : ℝ) ^ 2 * (P : ℝ) ^ 4 := by ring
  set N := ⌈(P : ℝ) ^ 4 / c ^ 4⌉₊ + 1
  have hN : (P : ℝ) ^ 4 / c ^ 4 < Nat.fib (N + 2) := by
    calc (P : ℝ) ^ 4 / c ^ 4 ≤ ⌈(P : ℝ) ^ 4 / c ^ 4⌉₊ := Nat.le_ceil _
      _ < N := by simp [N]
      _ ≤ Nat.fib (N + 2) := by exact_mod_cast Nat.fib_add_two_strictMono.id_le N
  rw [div_lt_iff₀ (by positivity), mul_comm] at hN
  linarith [key (N + 2) (by omega)]

end valuation_height_bounds_4
