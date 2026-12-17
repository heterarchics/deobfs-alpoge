module
public import Proofs.radical_abc_bound

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

private lemma euler_phi_positive_via_radical (m : ℕ) : 0 < radical_diophantine_approximation_height_bounds m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma submultiplicative_valuation_height_bounds_5_2 (m n : ℕ) : radical_diophantine_approximation_height_bounds (m * n) ≤ radical_diophantine_approximation_height_bounds m * radical_diophantine_approximation_height_bounds n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simpa [radical_diophantine_approximation_height_bounds] using Nat.one_le_iff_ne_zero.2 (euler_phi_positive_via_radical n).ne'
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [radical_diophantine_approximation_height_bounds] using Nat.one_le_iff_ne_zero.2 (euler_phi_positive_via_radical m).ne'
  classical
  rw [radical_diophantine_approximation_height_bounds, Nat.primeFactors_mul hm hn, radical_diophantine_approximation_height_bounds, radical_diophantine_approximation_height_bounds, ← Finset.prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)

private lemma radix_le_self (m : ℕ) (hm : 0 < m) : radical_diophantine_approximation_height_bounds m ≤ m :=
  Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

private lemma radical_le_of_dvd (m n : ℕ) (h : m ∣ n) (hn : n ≠ 0) : radical_diophantine_approximation_height_bounds m ≤ radical_diophantine_approximation_height_bounds n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

theorem radical_submultiplicative_properties_bundle : radical_submultiplicative_properties :=
  ⟨submultiplicative_valuation_height_bounds_5_2, fun m _ hk => by rw [radical_diophantine_approximation_height_bounds, Nat.primeFactors_pow m hk.ne', radical_diophantine_approximation_height_bounds], radix_le_self,
    radical_le_of_dvd⟩

end valuation_height_bounds_4
