module
public import Proofs.resultant_separability

@[expose] public section

namespace bounded_height_framework.squarefree_value_density_3

namespace radical_prime_factorization_bounds

theorem radical_factorization_bound (m q : ℕ) (hm : m ≠ 0) :
    (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m).factorization q ≤ 1 ∧ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m).factorization q ≤ m.factorization q := by
  have hsum : (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds m).factorization q = ∑ p ∈ m.primeFactors, (p.factorization q) := by
    unfold diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds
    rw [Nat.factorization_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Finsupp.finsetSum_apply]
  have log_height_bound : ∀ p ∈ m.primeFactors, p.factorization q = if p = q then 1 else 0 := by
    intro p hp
    rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_congr rfl log_height_bound, Finset.sum_ite_eq']
  split_ifs with hq
  · exact ⟨le_rfl, (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm
      (Nat.dvd_of_mem_primeFactors hq)⟩
  · exact ⟨zero_le_one, Nat.zero_le _⟩

theorem product_of_primes_factorization {J : ℕ} (p : Fin J → ℕ) (hp : ∀ i, (p i).Prime) (q : ℕ) :
    (∏ i, p i).factorization q = ∑ i, if p i = q then 1 else 0 := by
  rw [Nat.factorization_prod (fun i _ => (hp i).ne_zero), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hp i).factorization, Finsupp.single_apply]

theorem factorization_lower_bound_product {J : ℕ} (y : Fin J → ℕ) (p : Fin J → ℕ) (hp : ∀ i, (p i).Prime) (hy : ∀ i, y i ≠ 0)
    (hdvd : ∀ i, p i ^ 2 ∣ y i) (q : ℕ) :
    2 * ∑ i, (if p i = q then 1 else 0) ≤ (∏ i, y i).factorization q := by
  rw [Nat.factorization_prod (fun i _ => hy i), Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [mul_one]
    exact ((hp i).pow_dvd_iff_le_factorization (hy i)).1 (hdvd i) |>.trans_eq (by rw [h])
  · exact Nat.zero_le _

theorem radical_product_divides {J : ℕ} (y : Fin J → ℕ) (p : Fin J → ℕ) (hp : ∀ i, (p i).Prime)
    (hy : ∀ i, y i ≠ 0) (hdvd : ∀ i, p i ^ 2 ∣ y i) :
    diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (∏ i, y i) * ∏ i, p i ∣ ∏ i, y i := by
  have hN : ∏ i, y i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hy i
  have hR : diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (∏ i, y i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hP : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hp i).ne_zero
  refine (Nat.factorization_le_iff_dvd (mul_ne_zero hR hP) hN).1 fun q => ?_
  rw [Nat.factorization_mul hR hP, Finsupp.add_apply, product_of_primes_factorization p hp q]
  have h1 := radical_factorization_bound (∏ i, y i) q hN
  have h2 := factorization_lower_bound_product y p hp hy hdvd q
  omega

end radical_prime_factorization_bounds

open radical_prime_factorization_bounds in
theorem radical_divisibility_bound_squarefree_value_density_3_3 : radical_prime_factorization_bounds := by
  intro J x p hp hx hdvd
  have habs : (∏ i, x i).natAbs = ∏ i, (x i).natAbs := map_prod Int.natAbsHom x Finset.univ
  rw [habs]
  have hy : ∀ i, (x i).natAbs ≠ 0 := fun i => Int.natAbs_ne_zero.2 (hx i)
  have hd : ∀ i, p i ^ 2 ∣ (x i).natAbs := fun i => by
    have := Int.natAbs_dvd_natAbs.2 (hdvd i)
    simpa [Int.natAbs_pow] using this
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hy i))
    (radical_product_divides _ p hp hy hd)

end bounded_height_framework.squarefree_value_density_3
