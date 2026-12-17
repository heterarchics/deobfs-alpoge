module

public import Proofs.weierstrass_conductor_divisibility

@[expose] public section

namespace valuation_height_bounds_4

open valuation_height_bounds_4.weierstrass_curve_modular_arithmetic WeierstrassCurve

private noncomputable def tamagawa_number (W : WeierstrassCurve ℤ) (n : ℕ) : ℕ :=
  if h : n.Prime then
    haveI : Fact n.Prime := ⟨h⟩
    local_conductor_exponent_weierstrass_curve_modular_arithmetic ((W.baseChange ℚ).baseChange ℚ_[n])
  else 0

private theorem tamagawa_number_at_prime (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] :
    tamagawa_number W p = local_conductor_exponent_weierstrass_curve_modular_arithmetic ((W.baseChange ℚ).baseChange ℚ_[p]) := by
  simp [tamagawa_number, hp.out]

private theorem tamagawa_number_bounds (exp_nilpotent_intertiner : reduction_count_bounds_valuation_height_bounds_5_2) {W : WeierstrassCurve ℤ}
    (hΔ : W.Δ ≠ 0) (hW : minimal_discriminant W) {p : ℕ} (hp : p ∈ W.Δ.natAbs.primeFactors) :
    (¬ (p : ℤ) ∣ W.c₄ → tamagawa_number W p = 1) ∧
      ((p : ℤ) ∣ W.c₄ → 2 ≤ tamagawa_number W p ∧ tamagawa_number W p ≤ 2 + padicValNat p 1728) := by
  obtain ⟨hpr, hdvd, -⟩ := Nat.mem_primeFactors.mp hp
  have : Fact p.Prime := ⟨hpr⟩
  have h := exp_nilpotent_intertiner W p hΔ hW _ (tamagawa_number_at_prime W)
  have hd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.mpr hdvd
  exact ⟨h.2.1 hd, h.2.2 hd⟩

private theorem conductor_factorization (exp_nilpotent_intertiner : reduction_count_bounds_valuation_height_bounds_5_2) {W : WeierstrassCurve ℤ}
    (hΔ : W.Δ ≠ 0) (hW : minimal_discriminant W) :
    global_conductor (W.baseChange ℚ) = ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ tamagawa_number W p := by
  have hsupp : Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ tamagawa_number W p) ⊆
      (W.Δ.natAbs.primeFactors.subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Nat.mem_primeFactors]
    refine ⟨p.2, ?_, Int.natAbs_ne_zero.mpr hΔ⟩
    by_contra hdvd
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    refine hp ?_
    dsimp only
    rw [(exp_nilpotent_intertiner W p hΔ hW _ (tamagawa_number_at_prime W)).1 (mt Int.natCast_dvd.mp hdvd), pow_zero]
  have hfin : global_conductor (W.baseChange ℚ) = ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ tamagawa_number W p :=
    finprod_congr fun p ↦ by simp [tamagawa_number, p.2]
  rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ tamagawa_number W n),
    Finset.filter_true_of_mem fun p hp ↦ Nat.prime_of_mem_primeFactors hp]

private theorem prime_power_divisibility_valuation_height_bounds_5 {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, p ^ padicValNat p n ∣ n := by
  rw [Finset.prod_congr rfl fun p hp ↦ by rw [← Nat.factorization_def n (hS p hp)]]
  calc ∏ p ∈ S, p ^ n.factorization p
      ∣ ∏ p ∈ S ∪ n.primeFactors, p ^ n.factorization p :=
        Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        (Finset.prod_subset Finset.subset_union_right fun p _ hp ↦ by
          rw [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization]), pow_zero]).symm
    _ = n := Nat.prod_factorization_pow_eq_self hn

theorem conductor_theorem_export : reduction_bounds_imply_conductor_properties := by
  intro exp_nilpotent_intertiner
  refine ⟨fun W hΔ hW ↦ ?_, fun W hΔ hW ↦ ?_⟩
  · rw [conductor_factorization exp_nilpotent_intertiner hΔ hW, curve_radical_bound, discriminant_radical_bound_valuation_height_bounds_5]
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ ?_⟩
    have h := tamagawa_number_bounds exp_nilpotent_intertiner hΔ hW hp
    split_ifs with hc
    · exact pow_dvd_pow p (h.2 hc).1
    · rw [h.1 hc, pow_one]
  · rw [conductor_factorization exp_nilpotent_intertiner hΔ hW, curve_radical_bound, discriminant_radical_bound_valuation_height_bounds_5]
    calc ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ tamagawa_number W p
        ∣ ∏ p ∈ W.Δ.natAbs.primeFactors,
            ((if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) * p ^ padicValNat p 1728) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp ↦ by
            have h := tamagawa_number_bounds exp_nilpotent_intertiner hΔ hW hp
            split_ifs with hc
            · rw [← pow_add]
              exact pow_dvd_pow p (h.2 hc).2
            · rw [h.1 hc, pow_one]
              exact dvd_mul_right p _
      _ = (∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p) *
            ∏ p ∈ W.Δ.natAbs.primeFactors, p ^ padicValNat p 1728 :=
          Finset.prod_mul_distrib
      _ ∣ 1728 * ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
          rw [mul_comm]
          exact mul_dvd_mul_right (prime_power_divisibility_valuation_height_bounds_5 (by norm_num) _
            fun p hp ↦ Nat.prime_of_mem_primeFactors hp) _

end valuation_height_bounds_4
