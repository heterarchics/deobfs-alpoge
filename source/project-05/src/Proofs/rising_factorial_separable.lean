module
public import Proofs.root_separation_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace rising_factorial_polynomial

open Polynomial diophantine_approximation_height_bounds

def mv_poly_binomial_sum (k : ℕ) : ℤ[X] := ∏ l ∈ Finset.range k, (X + C ((l : ℤ) + 1))

theorem rising_factorial_separable (k : ℕ) : ((mv_poly_binomial_sum k).map (Int.castRingHom ℚ)).Separable := by
  have h : (mv_poly_binomial_sum k).map (Int.castRingHom ℚ) =
      ∏ l ∈ Finset.range k, (X - C (-((l : ℚ) + 1))) := by
    simp [mv_poly_binomial_sum, Polynomial.map_prod, sub_eq_add_neg]
  rw [h, Polynomial.separable_prod_X_sub_C_iff']
  intro x _ y _ hxy
  exact_mod_cast (by linarith : (x : ℚ) = y)

theorem rising_factorial_nat_degree (k : ℕ) : (mv_poly_binomial_sum k).natDegree = k := by
  rw [mv_poly_binomial_sum, Polynomial.natDegree_prod_of_monic _ _ (fun l _ => monic_X_add_C _)]
  rw [Finset.sum_congr rfl fun l _ => natDegree_X_add_C _]
  simp

theorem prod_range_eq_prod_Ioc (n k : ℕ) :
    ∏ l ∈ Finset.range k, (n + l + 1) = ∏ m ∈ Finset.Ioc n (n + k), m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, ← add_assoc, Finset.prod_Ioc_succ_top (Nat.le_add_right n k)]

theorem rising_factorial_eval_eq_prod_Ioc (n k : ℕ) :
    (mv_poly_binomial_sum k).eval (n : ℤ) = ((∏ m ∈ Finset.Ioc n (n + k), m : ℕ) : ℤ) := by
  rw [← prod_range_eq_prod_Ioc, mv_poly_binomial_sum, Polynomial.eval_prod]
  push_cast
  simp [add_assoc]

theorem radix_one_le (m : ℕ) : (1 : ℝ) ≤ (radical_diophantine_approximation_height_bounds m : ℝ) := by
  have h : 0 < radical_diophantine_approximation_height_bounds m := by
    unfold radical_diophantine_approximation_height_bounds
    exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  exact_mod_cast h

end rising_factorial_polynomial

open rising_factorial_polynomial

theorem factorial_coefficient_root_bound_main : rising_factorial_polynomial := by
  intro hCoeff R hR k hk j n hn
  have delta_bound_hypothesis := radix_one_le (∏ m ∈ Finset.Ioc n (n + k), m)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  rcases Nat.lt_or_ge k 2 with transfer_prop_a | transfer_prop_a
  · have from_membership : (k : ℝ) = 1 := by exact_mod_cast (show k = 1 by omega)
    have hle : (n : ℝ) ^ ((k : ℝ)     - 1 - 1 / ((j : ℝ) + 1)) ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos hn1
      have : (0 : ℝ) ≤ 1 / ((j : ℝ)   + 1) := by positivity
      linarith
    have r_nonneg : (0 : ℝ) ≤ R k (Nat.factorial (k + 1)) j := by positivity
    refine le_trans hle ?_
    nlinarith
  · have quadratic_form_real_part_nonnegativity : (n : ℤ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hpos : 0 < ∏ m ∈ Finset.Ioc  n (n + k), m :=
      Finset.prod_pos fun m hm => by have := (Finset.mem_Ioc.mp hm).1; omega
    have complex_sign_to_zmod2 : (mv_poly_binomial_sum k).eval (n : ℤ) ≠ 0 := by
      rw [rising_factorial_eval_eq_prod_Ioc]; exact_mod_cast hpos.ne'
    have total_coeff_degree : 2 ≤ (mv_poly_binomial_sum k).natDegree := by rw [rising_factorial_nat_degree]; exact transfer_prop_a
    have h := hR (mv_poly_binomial_sum k) (rising_factorial_separable k) total_coeff_degree (Nat.factorial (k + 1))
      (hCoeff k) j n quadratic_form_real_part_nonnegativity complex_sign_to_zmod2
    rw [rising_factorial_eval_eq_prod_Ioc, Int.natAbs_natCast, rising_factorial_nat_degree] at h
    have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by simp
    rw [habs] at h
    have hr0 : (0 : ℝ) ≤ (diophantine_approximation_height_bounds.radical_diophantine_approximation_height_bounds (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ) := by positivity
    nlinarith

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
