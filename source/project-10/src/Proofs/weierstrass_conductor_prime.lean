module

public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd

private theorem conductor_equals_prime_product (A B : ℤ) :
    global_conductor (weierstrass_curve_from_int A B) = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ local_conductor_of_pair p A B :=
  finprod_congr fun p ↦ by simp [local_conductor_of_pair, p.2]

private theorem prime_eq_two_or_three_or_ge_five {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  omega

theorem conductor_implies_main_result : conductor_implies_main_result_proposition := by
  intro h_cong_lift A B h_main_bound_2 hD
  have h_log_height_bound_6 : ∀ p : ℕ, p.Prime → 5 ≤ p → local_conductor_of_pair p A B = correction_exponent_weierstrass_curve_modular_arithmetic p A B :=
    fun p hp h5 ↦ h_cong_lift p hp h5 A B (h_main_bound_2 p hp) hD
  have hD' : (elliptic_curve_discriminant A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  set T : Finset ℕ := {p ∈ (elliptic_curve_discriminant A B).natAbs.primeFactors | 5 ≤ p} with hT
  have hprime : ∀ p ∈ insert 2 (insert 3 T), p.Prime := by
    simp only [Finset.mem_insert, hT, Finset.mem_filter, Nat.mem_primeFactors]
    rintro p (rfl | rfl | ⟨⟨hp, -⟩, -⟩)
    exacts [Nat.prime_two, Nat.prime_three, hp]
  have hsupp :
      Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ local_conductor_of_pair p A B) ⊆
      ((insert 2 (insert 3 T)).subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_insert, hT, Finset.mem_filter,
      Nat.mem_primeFactors]
    rcases prime_eq_two_or_three_or_ge_five p.2 with h | h | h5
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨⟨p.2, ?_, hD'⟩, h5⟩)
    by_contra hdvd
    refine hp ?_
    dsimp only
    simp [h_log_height_bound_6 p p.2 h5, correction_exponent_weierstrass_curve_modular_arithmetic, show ¬ (p : ℕ) < 5 by omega, Int.natCast_dvd, hdvd]
  have h_ramsey_bound : (2 : ℕ) ∉ insert 3 T := by simp [hT]
  have h_bound_22 : (3 : ℕ) ∉ T := by simp [hT]
  rw [conductor_equals_prime_product]
  change ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ local_conductor_of_pair p A B = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ local_conductor_of_pair n A B),
    Finset.filter_true_of_mem hprime,
    Finset.prod_insert h_ramsey_bound, Finset.prod_insert h_bound_22, product_of_powers_times_opaque, large_prime_factor_product,
    ← hT, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simp only [hT, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hp, hdvd, -⟩, h5⟩ := hp
  split_ifs with hA <;>
    simp [h_log_height_bound_6 p hp h5, correction_exponent_weierstrass_curve_modular_arithmetic, show ¬ p < 5 by omega, Int.natCast_dvd, hdvd, hA]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
