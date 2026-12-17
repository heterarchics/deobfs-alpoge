module

public import Proofs.tensor_table_approximation

@[expose] public section

open UniqueFactorizationMonoid

namespace entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds
variable {r m : ℕ}

def zmod_char_group_homomorphism (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
def factorization_exponent_stability_result (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
def index_var (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with zmod_char_group_homomorphism r (m.factorization l) = j, l ^ factorization_exponent_stability_result r (m.factorization l)

theorem ex_maps_to_ball (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex; split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.one_le_iff_ne_zero.2 (Fin.val_ne_zero_iff.2 h), Nat.lt_succ_iff.1 j.2⟩
private theorem ex_of_le_r_sq {v : ℕ} (boolean_component_weight : 0 < v) (h : v ≤ r ^ 2) :
    ex r (zmod_char_group_homomorphism r v) = v ∧ factorization_exponent_stability_result r v = 1 := by
  simp [ex, zmod_char_group_homomorphism, factorization_exponent_stability_result, h, Fin.ext_iff, boolean_component_weight.ne']
private theorem ex_of_gt_r_sq {v : ℕ} (h : r ^ 2 < v) : ex r (zmod_char_group_homomorphism r v) = r ∧ factorization_exponent_stability_result r v = v / r := by
  simp [ex, zmod_char_group_homomorphism, factorization_exponent_stability_result, Nat.not_le.2 h]
private theorem ex_mul_companion_le {v : ℕ} (boolean_component_weight : 0 < v) : ex r (zmod_char_group_homomorphism r v) * factorization_exponent_stability_result r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · simp [ex_of_le_r_sq boolean_component_weight h]
  · rw [(ex_of_gt_r_sq h).1, (ex_of_gt_r_sq h).2]; exact Nat.mul_div_le v r
private theorem ex_minus_one_times_lower_bound (hr : 1 ≤ r) {v : ℕ} (boolean_component_weight : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (zmod_char_group_homomorphism r v) : ℝ) - 1) * factorization_exponent_stability_result r v := by
  have hx : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hx0 : (r : ℝ) ≠ 0 := (zero_lt_one.trans_le hx).ne'
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_of_le_r_sq boolean_component_weight h).1, (ex_of_le_r_sq boolean_component_weight h).2]
    have : (0 : ℝ) ≤ 2 / r * v := by positivity
    push_cast; linarith
  · rw [(ex_of_gt_r_sq h).1, (ex_of_gt_r_sq h).2]
    have a : ((v + 1 : ℕ) : ℝ) ≤ (r * (v / r) + r : ℕ) := by
      exact_mod_cast Nat.lt_mul_div_succ v (by omega : 0 < r)
    have b : (r : ℝ) * (2 / r * v) = 2 * v := by field_simp
    have c : ((r ^ 2 : ℕ) : ℝ) < v := by exact_mod_cast h
    push_cast at a c
    refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < r)
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ r * (v / r : ℕ) + r - v - 1)]
theorem base_positive (j : Fin (r ^ 2 + 1)) : 0 < index_var r m j :=
  Finset.prod_pos fun l hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _
private theorem factorization_positive_prime_factorization_radical_bounds {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)
theorem base_pow_ex_dvd_m (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : index_var r m j ^ ex r j ∣ m := by
  rw [index_var, ← Finset.prod_pow]
  conv_rhs => rw [← Nat.factorization_prod_pow_eq_self hm]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun l hl => ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul]
  exact pow_dvd_pow l ((mul_comm _ _).trans_le (ex_mul_companion_le (factorization_positive_prime_factorization_radical_bounds h1)))
theorem base_dvd_m (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : index_var r m j ∣ m :=
  (dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (ex_maps_to_ball hr j).1)).trans (base_pow_ex_dvd_m hm j)
theorem bases_coprime {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') :
    Nat.Coprime (index_var r m j) (index_var r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨h1, rfl⟩ := Finset.mem_filter.1 hl
  obtain ⟨h2, rfl⟩ := Finset.mem_filter.1 hl'
  refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors h1)
    (Nat.prime_of_mem_primeFactors h2)).2 ?_)
  rintro rfl; exact h rfl
private theorem log_sum_reindex (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (index_var r m j) * g j =
    ∑ l ∈ m.primeFactors,
      g (zmod_char_group_homomorphism r (m.factorization l)) * factorization_exponent_stability_result r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => zmod_char_group_homomorphism r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [index_var, Nat.cast_prod, Real.log_prod, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hl
    rw [Nat.cast_pow, Real.log_pow]; ring
  · exact fun l hl => Nat.cast_ne_zero.2 (pow_ne_zero _
      (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1).ne')
private theorem log_norm_divisor_sum (m : ℕ) :
    Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m
private theorem log_radical_eq_sum_prime_logs (m : ℕ) :
    Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod]
  exact fun p hp => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hp).ne'
theorem log_base_pow_ex_le_log_m : ∑ j, Real.log (index_var r m j) * ex r j ≤ Real.log m := by
  rw [log_sum_reindex, log_norm_divisor_sum]
  exact Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right
    (by exact_mod_cast ex_mul_companion_le (factorization_positive_prime_factorization_radical_bounds hl)) (Real.log_natCast_nonneg l)
theorem log_radical_lower_bound (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (index_var r m j) * ((ex r j : ℝ) - 1) := by
  rw [log_sum_reindex, log_radical_eq_sum_prime_logs, log_norm_divisor_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  linarith [mul_le_mul_of_nonneg_right (ex_minus_one_times_lower_bound hr (factorization_positive_prime_factorization_radical_bounds hl))
    (Real.log_natCast_nonneg l)]
theorem log_radical_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul, Real.log_mul (by simp) (by simp)]
end entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds
