module
public import Proofs.squarefree_counting_conjecture

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3

namespace kfree_count_constant_polynomial

open Polynomial ArithmeticFunction

open scoped Classical in
theorem kfree_count_for_constant_polynomial (c : ℤ) (k X : ℕ) : count_kfree_evals (C c) k X = if k_free_integer k c then X else 0 := by
  unfold count_kfree_evals
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem local_contribution_sum_for_constant_polynomial (c : ℤ) (n : ℕ) : count_roots_mod_n (C c) n = if (n : ℤ) ∣ c then n else 0 := by
  unfold count_roots_mod_n
  simp only [eval_C]
  split_ifs with h <;> simp [h]

theorem moebius_coeff_C_power_identity (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) (d : ℕ) :
    (moebius d : ℝ) * count_roots_mod_n (C c) (d ^ k) / (d : ℝ) ^ k =
      if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0 := by
  rw [local_contribution_sum_for_constant_polynomial]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hdk : ((d : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  by_cases log_height_division_bound : ((d : ℕ) : ℤ) ^ k ∣ c
  · have hle : d ≤ c.natAbs := by
      have h1 : d ^ k ∣ c.natAbs := by
        have := Int.natAbs_dvd_natAbs.mpr log_height_division_bound
        simpa [Int.natAbs_pow] using this
      exact (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hc) h1)
    have hmem : d ∈ Finset.Icc 1 c.natAbs := Finset.mem_Icc.mpr ⟨hd, hle⟩
    have hcast : (((d ^ k : ℕ) : ℤ)) ∣ c := by exact_mod_cast log_height_division_bound
    simp only [hcast, hmem, log_height_division_bound, and_self, ↓reduceIte]
    push_cast
    field_simp
  · simp [log_height_division_bound]

open scoped Classical in
theorem opaque_function_C_k_eq_ite (hM : kth_power_radical) (c : ℤ) (hc : c ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    dirichlet_series_root_count (C c) k = if k_free_integer k c then 1 else 0 := by
  classical
  unfold dirichlet_series_root_count
  simp_rw [moebius_coeff_C_power_identity c hc k hk]
  rw [tsum_eq_sum (s := Finset.Icc 1 c.natAbs) (fun d hd => by simp [hd])]
  have key := hM k c c.natAbs hk hc le_rfl
  rw [Finset.sum_filter] at key
  have hsum : ∑ d ∈ Finset.Icc 1 c.natAbs,
      (if d ∈ Finset.Icc 1 c.natAbs ∧ ((d : ℕ) : ℤ) ^ k ∣ c then (moebius d : ℝ) else 0) =
      ((∑ d ∈ Finset.Icc 1 c.natAbs, if ((d : ℕ) : ℤ) ^ k ∣ c then moebius d else 0 : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun d hd => ?_)
    simp only [hd, true_and]
  rw [hsum, key]
  split_ifs <;> simp

end kfree_count_constant_polynomial

open Polynomial kfree_count_constant_polynomial in
theorem moebius_sum_implies_linear_counting_constant_polys (hM : kth_power_radical) : kfree_count_constant_polynomial := by
  intro f hsep total_coeff_degree k hk X
  have hf : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero total_coeff_degree
  set c := f.coeff 0
  have hc : c ≠ 0 := by
    intro h0
    rw [hf, h0, map_zero, Polynomial.map_zero] at hsep
    exact not_separable_zero hsep
  rw [hf, kfree_count_for_constant_polynomial, opaque_function_C_k_eq_ite hM c hc k (by omega)]
  split_ifs <;> simp

end bounded_height_framework.squarefree_value_density_3
