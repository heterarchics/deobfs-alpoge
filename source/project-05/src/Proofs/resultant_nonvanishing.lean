module

public import Proofs.orbit_prime_divisors
public import Proofs.iterated_map_evaluation

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.algebraic_height_bounds

open MvPolynomial rigid_pair height_bound_framework

theorem resultant_nonvanishing_alias : resultant_nonvanishing := by
  intro F _ d f β i hd h
  have hpos : d ^ i ≠ 0 := pow_ne_zero _ (by omega)
  have hc := coprime_dehomogenized_factors f β i
  rw [h, isCoprime_zero_left] at hc
  obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp hc
  have hA : specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration i 0) = Polynomial.C β * specialized_aeval (f.iterated_polynomial_substitution_resultant_iteration i 1) := by
    rw [← sub_eq_zero, ← h]
    simp [specialized_aeval, difference_polynomial_resultant_iteration, Polynomial.C_eq_algebraMap]
  have h1 : eval ![1, 0] (f.iterated_polynomial_substitution_resultant_iteration i 1) = 0 := by
    rw [← coeff_n_eq_eval_homogeneous (iterate_homogeneous_degree_valuation_height_bounds_5 f i 1), ← hr,
      Polynomial.coeff_C_of_ne_zero hpos]
  have h0 : eval ![1, 0] (f.iterated_polynomial_substitution_resultant_iteration i 0) = 0 := by
    rw [← coeff_n_eq_eval_homogeneous (iterate_homogeneous_degree_valuation_height_bounds_5 f i 0), hA, ← hr,
      ← Polynomial.C_mul, Polynomial.coeff_C_of_ne_zero hpos]
  have hx : (![1, 0] : Fin 2 → F) ≠ 0 := fun h => by simpa using congrFun h 0
  apply f.iterate_apply_nonzero hx i
  rw [iterated_map_eval_property_main]
  funext e
  fin_cases e <;> simp [h0, h1]

end valuation_height_bounds_4.algebraic_height_bounds
