module
public import Proofs.squarefree_gap_density_4

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density

open diophantine_approximation_height_bounds

namespace radical_properties

theorem radical_le_self_valuation_height_bounds_5_3 {m : ℕ} (hm : m ≠ 0) : radical_diophantine_approximation_height_bounds m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem radical_le_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : radical_diophantine_approximation_height_bounds m ≤ radical_diophantine_approximation_height_bounds n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

theorem radical_of_power (m : ℕ) {k : ℕ} (hk : k ≠ 0) : radical_diophantine_approximation_height_bounds (m ^ k) = radical_diophantine_approximation_height_bounds m := by
  unfold radical_diophantine_approximation_height_bounds
  rw [Nat.primeFactors_pow m hk]

theorem radical_product_bound_radical_properties {n a b c d : ℕ} (hn : 0 < n) (ha : n = a ^ 2 * b ^ 3)
    (hc : n + 1 = c ^ 2 * d ^ 3) : radical_diophantine_approximation_height_bounds (n * 1 * (n + 1)) ≤ a * b * c * d := by
  have kernel_nonzero : a * b * c * d ≠ 0 := by
    have h1 : a ^ 2 * b ^ 3 ≠ 0 := by omega
    have h2 : c ^ 2 * d ^ 3 ≠ 0 := by omega
    simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at h1 h2 ⊢
    exact ⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩
  have hdvd : n * 1 * (n + 1) ∣ (a * b * c * d) ^ 3 := by
    rw [mul_one, hc, ha]
    exact ⟨a * c, by ring⟩
  calc radical_diophantine_approximation_height_bounds (n * 1 * (n + 1)) ≤ radical_diophantine_approximation_height_bounds ((a * b * c * d) ^ 3) :=
        radical_le_of_dvd hdvd (pow_ne_zero 3 kernel_nonzero)
    _ = radical_diophantine_approximation_height_bounds (a * b * c * d) := radical_of_power _ (by norm_num)
    _ ≤ a * b * c * d := radical_le_self_valuation_height_bounds_5_3 kernel_nonzero

end radical_properties

open radical_properties in
theorem subpolynomial_growth_coprime_factors : radical_properties := by
  intro ε K hε hK n a b c d hn ha hc
  have habc := hK n 1 (n + 1) hn one_pos (Nat.coprime_one_right n) rfl
  have delta_bound_hypothesis := radical_product_bound_radical_properties hn ha hc
  have h_product_bound_3 : (a * b * c * d) ^ 2 * (b * d) ≤ (n + 1) ^ 2 := by
    have : (a * b * c * d) ^ 2 * (b * d) = n * (n + 1) := by rw [ha] at hc ⊢; rw [hc]; ring
    rw [this, sq]
    exact Nat.mul_le_mul_right _ (Nat.le_succ n)
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with card_def_x
  set B : ℝ := ((b * d : ℕ) : ℝ) with b_def
  set P : ℝ := ((a * b * c * d : ℕ) : ℝ) with h_p_def_3
  set R : ℝ := ((radical_diophantine_approximation_height_bounds (n * 1 * (n + 1)) : ℕ) : ℝ) with r_def
  have hN : 0 < N := by positivity
  have hB : 0 ≤ B := by positivity
  have hP : 0 ≤ P := by positivity
  have hR : 0 ≤ R := by positivity
  have epsilon_minus_one_mem : 0 ≤ 1 + ε := by linarith
  have ht : 0 ≤ (1 + ε) / 2 := by linarith
  have h_abc_apply : N ≤ K * R ^ (1 + ε) := by simpa [card_def_x, r_def] using habc
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    have : K * R ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.rpow_nonneg hR _)
    linarith
  have algebra_map_injective_2 : R ^ (1 + ε) ≤ P ^ (1 + ε) :=
    Real.rpow_le_rpow hR (by simp only [r_def, h_p_def_3]; exact_mod_cast delta_bound_hypothesis) epsilon_minus_one_mem
  have H_product_rule : P ^ 2 * B ≤ N ^ 2 := by
    simp only [h_p_def_3, b_def, card_def_x]; exact_mod_cast h_product_bound_3
  have house_pow_le_pow_house : (P ^ 2 * B) ^ ((1 + ε) / 2) ≤ (N ^ 2) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow (by positivity) H_product_rule ht
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((1 + ε) / 2) = x ^ (1 + ε) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) hB, hsq P hP, hsq N hN.le,
    Real.rpow_add hN, Real.rpow_one] at house_pow_le_pow_house
  have key : N * B ^ ((1 + ε) / 2) ≤ N * (K * N ^ ε) := by
    calc N * B ^ ((1 + ε) / 2) ≤ K * R ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right h_abc_apply (Real.rpow_nonneg hB _)
      _ ≤ K * P ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left algebra_map_injective_2 hK0)
            (Real.rpow_nonneg hB _)
      _ = K * (P ^ (1 + ε) * B ^ ((1 + ε) / 2)) := by ring
      _ ≤ K * (N * N ^ ε) := mul_le_mul_of_nonneg_left house_pow_le_pow_house hK0
      _ = N * (K * N ^ ε) := by ring
  exact le_of_mul_le_mul_left key hN

end bounded_height_framework.squarefree_gap_density
