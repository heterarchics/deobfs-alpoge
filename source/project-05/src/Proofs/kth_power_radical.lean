module
public import Proofs.squarefree_value_density_3

@[expose] public section

noncomputable section
namespace bounded_height_framework.squarefree_value_density_3

namespace kth_power_radical

open ArithmeticFunction

def k_th_power_radical (k m : ℕ) : ℕ := ∏ p ∈ m.primeFactors with p ^ k ∣ m, p

theorem prime_factors_of_kth_power_radical (k m : ℕ) :
    (k_th_power_radical k m).primeFactors = {p ∈ m.primeFactors | p ^ k ∣ m} :=
  Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1

theorem kth_power_radical_nonzero (k m : ℕ) : k_th_power_radical k m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).ne_zero

theorem product_of_prime_powers_divides {k m : ℕ} (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime)
    (hdvd : ∀ p ∈ s, p ^ k ∣ m) : ∏ p ∈ s, p ^ k ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : (a ^ k).Coprime (∏ p ∈ s, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow _ _ ?_
      refine (Nat.coprime_primes (hprime a (Finset.mem_insert_self a s))
        (hprime p (Finset.mem_insert_of_mem hp))).2 ?_
      rintro rfl
      exact ha hp
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

theorem kth_power_radical_pow_divides_m (k m : ℕ) : k_th_power_radical k m ^ k ∣ m := by
  unfold k_th_power_radical
  rw [← Finset.prod_pow]
  exact product_of_prime_powers_divides _ (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
    (fun _ hp => (Finset.mem_filter.1 hp).2)

theorem squarefree_divisor_of_kth_power_radical {k m d : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0) (hd : Squarefree d)
    (hdk : d ^ k ∣ m) : d ∣ k_th_power_radical k m := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  have hpk : p ^ k ∣ m := (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) k).trans hdk
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, ?_, hm⟩, hpk⟩
  exact (dvd_pow_self p (by omega)).trans hpk

theorem kth_power_radical_eq_one_iff {k m : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0) :
    k_th_power_radical k m = 1 ↔ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m := by
  have h := prime_factors_of_kth_power_radical k m
  constructor
  · intro h1 p hp hpk
    have hmem : p ∈ {p ∈ m.primeFactors | p ^ k ∣ m} :=
      Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p (by omega)).trans hpk, hm⟩, hpk⟩
    rw [← h, h1] at hmem
    simp at hmem
  · intro hno
    have hempty : (k_th_power_radical k m).primeFactors = ∅ := by
      rw [h, Finset.filter_eq_empty_iff]
      exact fun p hp => hno p (Nat.prime_of_mem_primeFactors hp)
    rcases Nat.primeFactors_eq_empty.1 hempty with h0 | h1
    · exact absurd h0 (kth_power_radical_nonzero k m)
    · exact h1

theorem sum_moebius_divisors_eq_ite (n : ℕ) : ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

end kth_power_radical

open kth_power_radical ArithmeticFunction in
theorem moebius_divisors_identity : kth_power_radical := by
  intro k n B hk hn hB
  have hm : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  have hcast : ∀ d : ℕ, ((d : ℕ) : ℤ) ^ k ∣ n ↔ d ^ k ∣ n.natAbs := fun d => by
    rw [← Int.natCast_dvd]; push_cast; rfl
  have hsub : (k_th_power_radical k n.natAbs).divisors ⊆
      {d ∈ Finset.Icc 1 B | ((d : ℕ) : ℤ) ^ k ∣ n} := by
    intro d hd
    have moller_char_formula := Nat.dvd_of_mem_divisors hd
    have hdk : d ^ k ∣ n.natAbs := (pow_dvd_pow_of_dvd moller_char_formula k).trans (kth_power_radical_pow_divides_m k n.natAbs)
    have moller_character_formula : 0 < d := Nat.pos_of_mem_divisors hd
    have hle : d ≤ n.natAbs :=
      (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdk)
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨moller_character_formula, hle.trans hB⟩, (hcast d).2 hdk⟩
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ d ∈ {d ∈ Finset.Icc 1 B | ((d : ℕ) : ℤ) ^ k ∣ n},
      d ∉ (k_th_power_radical k n.natAbs).divisors → moebius d = 0 := by
    intro d hd hnot
    by_contra hμ
    have hsq := moebius_ne_zero_iff_squarefree.1 hμ
    have hdk := (hcast d).1 (Finset.mem_filter.1 hd).2
    exact hnot (Nat.mem_divisors.2 ⟨squarefree_divisor_of_kth_power_radical hk hm hsq hdk, kth_power_radical_nonzero k n.natAbs⟩)
  rw [← Finset.sum_subset hsub house_zero_eq_zero_house_function_and_theta_polynomials, sum_moebius_divisors_eq_ite]
  have hiff : k_th_power_radical k n.natAbs = 1 ↔ k_free_integer k n := by
    rw [kth_power_radical_eq_one_iff hk hm]
    refine ⟨fun h => ⟨hn, fun p hp hpk => h p hp ((hcast p).1 (by exact_mod_cast hpk))⟩,
      fun h p hp hpk => h.2 p hp ?_⟩
    exact_mod_cast (hcast p).2 hpk
  by_cases h : k_free_integer k n <;> simp [h, hiff]

end bounded_height_framework.squarefree_value_density_3
