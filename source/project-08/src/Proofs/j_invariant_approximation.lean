module
public import Proofs.j_invariant_integer_coefficients

@[expose] public section

namespace valuation_height_bounds_4

open PowerSeries

private lemma factorial_power_nonzero_valuation_height_bounds_5_3 (K : Type) [Field K] [CharZero K] (n : ℕ) :
    (((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n)) ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.mul_ne_zero (by norm_num) (Nat.factorial_ne_zero _)))

private lemma aeval_map_int_to_rat_eq_aeval (K : Type) [Field K] [CharZero K] (u : K) (Q : Polynomial ℤ) :
    Polynomial.aeval u (Q.map (Int.castRingHom ℚ)) = Polynomial.aeval u Q := by
  rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

theorem j_invariant_main_consequence_valuation_height_bounds_5_2 : j_invariant_main_consequence_valuation_height_bounds_5_3 := by
  intro hP hI j₀ hj
  obtain ⟨p, total_coeff_degree, hiff⟩ := hP j₀ hj
  have cubic_diophantine_bound_for_helper_fn : ∀ (K : Type) [Field K] [CharZero K] (u : K), u ≠ 0 →
      modular_equation_condition (j₀ : K) u (PowerSeries.mk fun n => Polynomial.aeval u (p n)) :=
    fun K _ _ u hu => (hiff K u _ hu).2 fun n => by rw [coeff_mk]
  choose Q hQ hQb using hI j₀ p hj total_coeff_degree cubic_diophantine_bound_for_helper_fn
  refine ⟨Q, fun n => ⟨?_, hQb n⟩, ?_⟩
  · rw [← Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int (Int.castRingHom ℚ)),
      hQ n]
    exact (Polynomial.natDegree_smul_le _ _).trans (total_coeff_degree n)
  · intro K _ _ u φ hu
    rw [hiff K u φ hu]
    refine forall_congr' fun n => ?_
    rw [← aeval_map_int_to_rat_eq_aeval K u, hQ n, map_smul, Algebra.smul_def]
    simp only [map_pow, map_natCast]
    exact (mul_right_inj' (factorial_power_nonzero_valuation_height_bounds_5_3 K n)).symm

end valuation_height_bounds_4
