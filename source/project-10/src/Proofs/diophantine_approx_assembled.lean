module
public import Proofs.cusp_form_integral_decay

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma prime_power_decomposition (x : ℤ) (p : ℕ) :
    ∃ k : ℕ, (if (p : ℤ) ∣ x then p ^ 2 else p) = p ^ k := by
  split_ifs
  · exact ⟨2, rfl⟩
  · exact ⟨1, (pow_one p).symm⟩

theorem diophantine_approximation_assembled : chain_to_valuation_height_bounds_5_2 := by
  intro h_bound_25 h_applied_lemma h_intro_21 W M f a _ hE hf
  obtain ⟨-, imaginary_part_inequality, hrec⟩ := hE
  have h_submodule_base_ge_one : a 1 ≠ 0 := by rw [imaginary_part_inequality]; exact one_ne_zero
  unfold curve_radical_bound discriminant_radical_bound_valuation_height_bounds_5
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro p hp q hq hpq
    obtain ⟨k, hk⟩ := prime_power_decomposition W.c₄ p
    obtain ⟨l, hl⟩ := prime_power_decomposition W.c₄ q
    simp only [Function.onFun]
    rw [hk, hl, ← Nat.coprime_iff_isRelPrime]
    exact Nat.coprime_pow_primes k l (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hpq
  · intro p hp
    obtain ⟨hpp, h_coeff_degree, -⟩ := Nat.mem_primeFactors.1 hp
    have hdvd : (p : ℤ) ∣ W.Δ := Int.natCast_dvd.2 h_coeff_degree
    have reduce_polynomial_identity_to_S : ∀ n, a (p * n) = hasse_count W p * a n := by
      intro n
      simp [hrec p n hpp, bad_reduction_indicator, hdvd]
    have pred_trace := (h_bound_25 W p hpp).2 hdvd
    split_ifs with hc
    · simp only [hc, ↓reduceIte] at pred_trace
      have h0 : hasse_count W p = 0 := (pow_eq_zero_iff two_ne_zero).1 pred_trace
      exact h_intro_21 M p f a hpp hf h_submodule_base_ge_one fun n => by rw [reduce_polynomial_identity_to_S, h0, zero_mul]
    · exact h_applied_lemma M p f a (hasse_count W p) hpp hf h_submodule_base_ge_one reduce_polynomial_identity_to_S

end valuation_height_bounds_4
