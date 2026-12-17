module

public import Proofs.tensor_table_approximation_bounds

@[expose] public section

open UniqueFactorizationMonoid

namespace entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds
variable {r m : ℕ}

def mk_word (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
def exists_root_extending_independent_tuple (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
def index_var (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with mk_word r (m.factorization l) = j, l ^ exists_root_extending_independent_tuple r (m.factorization l)

theorem ex_bounds_prime_factorization_radical_bounds_2 (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex
  split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), Nat.le_of_lt_succ j.2⟩

private theorem ex_small_multiplicity {v : ℕ} (ratio_le_sum_cross : 0 < v) (h : v ≤ r ^ 2) : ex r (mk_word r v) = v ∧ exists_root_extending_independent_tuple r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => ratio_le_sum_cross.ne' (congrArg Fin.val e)
  simp only [ex, mk_word, exists_root_extending_independent_tuple, h, ↓reduceDIte, ↓reduceIte, this, and_self]

private theorem ex_large_multiplicity {v : ℕ} (h : r ^ 2 < v) : ex r (mk_word r v) = r ∧ exists_root_extending_independent_tuple r v = v / r := by
  simp only [ex, mk_word, exists_root_extending_independent_tuple, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

private theorem ex_times_le_multiplicity {v : ℕ} (ratio_le_sum_cross : 0 < v) : ex r (mk_word r v) * exists_root_extending_independent_tuple r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_small_multiplicity ratio_le_sum_cross h).2, (ex_small_multiplicity ratio_le_sum_cross h).1, mul_one]
  · rw [(ex_large_multiplicity h).2, (ex_large_multiplicity h).1]
    exact Nat.mul_div_le v r

private theorem ex_minus_one_times_lower_bound (hr : 1 ≤ r) {v : ℕ} (ratio_le_sum_cross : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (mk_word r v) : ℝ) - 1) * exists_root_extending_independent_tuple r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_small_multiplicity ratio_le_sum_cross h).2, (ex_small_multiplicity ratio_le_sum_cross h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(ex_large_multiplicity h).2, (ex_large_multiplicity h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

theorem factor_positive (j : Fin (r ^ 2 + 1)) : 0 < index_var r m j :=
  Finset.prod_pos fun _ hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _

private theorem prime_factorization_positive {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)

theorem factor_power_divides_m (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : index_var r m j ^ ex r j ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [index_var, ← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.factorization l) fun l hl => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨hl', e⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul, mul_comm, ← e]
  exact pow_dvd_pow _ (ex_times_le_multiplicity (prime_factorization_positive hl'))

theorem factor_divides_m (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : index_var r m j ∣ m :=
  (dvd_pow_self _ (Nat.ne_of_gt (ex_bounds_prime_factorization_radical_bounds_2 hr j).1)).trans (factor_power_divides_m hm j)

theorem factors_pairwise_coprime {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') : Nat.Coprime (index_var r m j) (index_var r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl') ?_
  rintro rfl
  exact h (e.symm.trans e')

private theorem log_factor_sum_decomposition (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (index_var r m j) * g j =
    ∑ l ∈ m.primeFactors, g (mk_word r (m.factorization l)) * exists_root_extending_independent_tuple r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => mk_word r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [index_var, Nat.cast_prod, Real.log_prod fun l hl => ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Nat.cast_pow, Real.log_pow]
    ring
  · exact Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _).ne'

private theorem log_prime_factorization_identity (m : ℕ) : Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m

private theorem log_radical_identity (m : ℕ) : Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hl).ne']

theorem weighted_log_sum_le_log_m : ∑ j, Real.log (index_var r m j) * ex r j ≤ Real.log m := by
  rw [log_factor_sum_decomposition, log_prime_factorization_identity]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg l)
  exact_mod_cast ex_times_le_multiplicity (prime_factorization_positive hl)

theorem log_radical_gap_lower_bound (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (index_var r m j) * ((ex r j : ℝ) - 1) := by
  rw [log_factor_sum_decomposition, log_radical_identity, log_prime_factorization_identity, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_right (ex_minus_one_times_lower_bound hr (prime_factorization_positive hl)) (Real.log_natCast_nonneg l)
  linarith

theorem radical_multiplicative {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.2 (Nat.radical_pos m)).ne' (Nat.cast_pos.2 (Nat.radical_pos n)).ne']

end entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds
