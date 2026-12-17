module
public import Proofs.squarefree_value_density_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3
open Polynomial

namespace squarefree_power_growth_bound

theorem local_contribution_sum_at_one_equals_one (f : ℤ[X]) : count_roots_mod_n f 1 = 1 := by
  simp [count_roots_mod_n]

theorem local_contribution_sum_bounded_by_degree (f : ℤ[X]) (n : ℕ) : count_roots_mod_n f n ≤ n := by
  unfold count_roots_mod_n
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem height_multiplicative_over_prime_powers (hM : eval_mod_divisibility) (f : ℤ[X]) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    count_roots_mod_n f (∏ p ∈ S, p ^ k) = ∏ p ∈ S, count_roots_mod_n f (p ^ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [local_contribution_sum_at_one_equals_one]
  | insert a S ha ih =>
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ k) (∏ p ∈ S, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow k k ?_
      exact (Nat.coprime_primes hpa (hS' p hp)).mpr fun h => ha (h ▸ hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hM f _ _ hcop, ih hS']

end squarefree_power_growth_bound

open squarefree_power_growth_bound in
theorem main_theorem_under_hypotheses_squarefree_value_density_3 (hM : eval_mod_divisibility) (hB : bezout_derivative_condition) (hP : zmod_poly_reduction)
    (hL : hensel_lemma_mod_arith) : squarefree_power_growth_bound := by
  classical
  intro f k hsep total_coeff_degree hk
  obtain ⟨u, w, D, hD, h_bezout⟩ := hB f hsep
  have hf : f ≠ 0 := by
    rintro rfl
    simp at total_coeff_degree
  set E : ℤ := D * f.leadingCoeff with h_etale_chart_3
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with h_p_def_2
  refine ⟨∏ p ∈ P, p ^ k, fun d hd => ?_⟩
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
    _ ≤ (∏ p ∈ P, p ^ k) * f.natDegree ^ d.primeFactors.card := Nat.mul_le_mul_right _ hC

end bounded_height_framework.squarefree_value_density_3
