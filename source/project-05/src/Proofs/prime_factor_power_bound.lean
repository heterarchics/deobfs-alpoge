module
public import Proofs.resultant_bezout_bounds
public import Proofs.local_contribution_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
open Polynomial

namespace prime_factor_power_product_bound

theorem prod_prime_factors_pow_le_n_pow (n k : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ k ≤ n ^ k := by
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)) k

end prime_factor_power_product_bound

open squarefree_power_growth_bound prime_factor_power_product_bound in
theorem squarefree_counting_bound_from_multiplicativity (hM : eval_mod_divisibility) (hB : bounded_discriminant_bezout) (hP : zmod_poly_reduction)
    (hL : hensel_lemma_mod_arith) : prime_factor_power_product_bound := by
  classical
  intro f H k hsep total_coeff_degree hH hk d hd
  obtain ⟨u, w, D, hD, h_obtain_mid, h_bezout⟩ := hB f hsep total_coeff_degree H hH
  have hf : f ≠ 0 := by
    rintro rfl
    simp at total_coeff_degree
  set E : ℤ := D * f.leadingCoeff with h_etale_chart_3
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with h_p_def_2
  have h_e_bounded : E.natAbs ≤ factorial_power_bound_computable_height_bound_parameters f.natDegree H * H := by
    have h1 : (D.natAbs : ℤ) ≤ factorial_power_bound_computable_height_bound_parameters f.natDegree H := by rwa [Int.natCast_natAbs]
    have h2 : (f.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [Int.natCast_natAbs]
      exact hH _
    rw [h_etale_chart_3, Int.natAbs_mul]
    exact Nat.mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
  have h_subset_span : ∏ p ∈ P, p ^ k ≤ factorial_power_bound_to_k f.natDegree H k :=
    (prod_prime_factors_pow_le_n_pow _ k (Int.natAbs_ne_zero.mpr hE)).trans (Nat.pow_le_pow_left h_e_bounded k)
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdk : d ^ k = ∏ p ∈ d.primeFactors, p ^ k := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hd]
  have hloc : ∀ p ∈ d.primeFactors,
      count_roots_mod_n f (p ^ k) ≤ (if p ∈ P then p ^ k else 1) * f.natDegree := by
    intro p hp
    have hpp := hprime p hp
    split_ifs with h_mul_ne_zero
    · exact (local_contribution_sum_bounded_by_degree f _).trans (Nat.le_mul_of_pos_right _ total_coeff_degree)
    · have n_le_e : ¬ (p : ℤ) ∣ E := by
        intro h
        exact h_mul_ne_zero (Nat.mem_primeFactors.mpr ⟨hpp, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hE⟩)
      have h_n_le_d : ¬ (p : ℤ) ∣ D := fun h => n_le_e (h.mul_right _)
      have hnl : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => n_le_e (h.mul_left _)
      rw [one_mul]
      exact (hL f u w D h_bezout p hpp h_n_le_d k hk).trans (hP f p hpp hnl)
  have hsub : (d.primeFactors.filter (· ∈ P)) ⊆ P := fun _ hx => (Finset.mem_filter.mp hx).2
  have hC : ∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k ≤ ∏ p ∈ P, p ^ k := by
    refine Nat.le_of_dvd ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos k
  calc count_roots_mod_n f (d ^ k) = ∏ p ∈ d.primeFactors, count_roots_mod_n f (p ^ k) := by
        rw [hdk, height_multiplicative_over_prime_powers hM f k _ hprime]
    _ ≤ ∏ p ∈ d.primeFactors, (if p ∈ P then p ^ k else 1) * f.natDegree :=
        Finset.prod_le_prod hloc
    _ = (∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k) * f.natDegree ^ d.primeFactors.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_filter]
    _ ≤ factorial_power_bound_to_k f.natDegree H k * f.natDegree ^ d.primeFactors.card :=
        Nat.mul_le_mul_right _ (hC.trans h_subset_span)

end bounded_height_framework.squarefree_value_density_3.equal_sums_powers_main
