module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open MvPolynomial

theorem good_om_condition_implies_coprime_factorization : from_weighted_homogeneity_frobenius_approximation := by
  intro p _ a b h om Q hom
  obtain ⟨u, v, g, w, rfl, hu, hrel, -⟩ := hom
  classical
  have house_pow_le_pow_house : ∀ n : ℕ, (u ^ n).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (w * n) := by
    intro n
    induction n with
    | zero => simpa using isWeightedHomogeneous_one (σ := Fin 2) (R := base_ring_p p) (bounded_height_framework.diophantine_approximation_bounds_2.wt a b)
    | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hu
  set N := Q.natDegree
  set Q' : poly_over_mv_poly p := ∑ i ∈ Finset.range (N + 1),
    Polynomial.C (Q.coeff i * u ^ (N - i)) * (Polynomial.X - Polynomial.C v) ^ i with hQ'
  have key : Polynomial.eval₂RingHom Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) Q' =
      Polynomial.C (u ^ N) * Q := by
    rw [hQ']
    simp only [map_sum, map_mul, map_pow, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    conv_rhs => rw [Q.as_sum_range_C_mul_X_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [add_sub_cancel_right]
    simp only [map_mul, map_pow, mul_pow]
    rw [← pow_sub_mul_pow (Polynomial.C u) hi']
    ring
  refine ⟨u ^ N, w * N, Q'.natDegree, fun j => Q'.coeff j, house_pow_le_pow_house N, hrel.pow_left, fun j => by simp, ?_⟩
  rw [← key, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
