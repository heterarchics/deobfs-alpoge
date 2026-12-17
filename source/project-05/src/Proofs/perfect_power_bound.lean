module
public import Proofs.radical_abc_bound

public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds

theorem alias_of_main_theorem_4 : perfect_power_bound := by
  rintro k n ⟨hn, term_zudnvw⟩
  calc radical_diophantine_approximation_height_bounds n ^ k = ∏ p ∈ n.primeFactors, p ^ k := (Finset.prod_pow _ _ _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      refine Finset.prod_le_prod fun p hp => ?_
      have hp' := Nat.prime_of_mem_primeFactors hp
      exact Nat.pow_le_pow_right hp'.pos <|
        (hp'.pow_dvd_iff_le_factorization hn.ne').1 (term_zudnvw p hp' (Nat.dvd_of_mem_primeFactors hp))
    _ = n := Nat.prod_factorization_pow_eq_self hn.ne'

end valuation_height_bounds_4
