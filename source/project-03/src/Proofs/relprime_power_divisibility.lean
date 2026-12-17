module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure

private theorem linear_substitution_injective_on_polys {R : Type} [CommRing R] [IsDomain R] {u v : R} (hu : u ≠ 0)
    {D : Polynomial R} (hD : D.comp (Polynomial.C u * Polynomial.X + Polynomial.C v) = 0) : D = 0 := by
  by_contra kernel_nonzero
  have total_coeff_degree : (Polynomial.C u * Polynomial.X + Polynomial.C v).natDegree = 1 := Polynomial.natDegree_linear hu
  have h_linear_map_3 : (Polynomial.C u * Polynomial.X + Polynomial.C v).leadingCoeff = u := by
    first
      | exact Polynomial.leadingCoeff_linear hu
      | (rw [Polynomial.leadingCoeff, total_coeff_degree]; simp)
  have hlc := Polynomial.leadingCoeff_comp (p := D) (q := Polynomial.C u * Polynomial.X + Polynomial.C v)
    (by rw [total_coeff_degree]; exact one_ne_zero)
  rw [hD, Polynomial.leadingCoeff_zero, h_linear_map_3] at hlc
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr kernel_nonzero) (pow_ne_zero _ hu) hlc.symm

private theorem relprime_power_divisibility {R : Type} [CommRing R] [DecompositionMonoid R] {x h y : R} (m : ℕ)
    (hx : IsRelPrime x h) (hd : h ^ m ∣ x * y) : h ^ m ∣ y := by
  have hp : IsRelPrime (h ^ m) x := by
    first
      | exact hx.symm.pow_left
      | exact IsRelPrime.pow_left hx.symm
  first
    | exact hp.dvd_of_dvd_mul_left hd
    | exact hp.dvd_of_dvd_mul_right hd
    | exact hp.dvd_of_dvd_mul_left (by rwa [mul_comm] at hd)
    | exact hp.dvd_of_dvd_mul_right (by rwa [mul_comm] at hd)

theorem module_instance_3 : relprime_coefficient_divisibility := by
  classical
  intro p _ a b r T h u v c Q hu h_ae_linear h_condition_3 hc j hj
  haveI : DecompositionMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p) := by
    first
      | exact inferInstance
      | (letI := UniqueFactorizationMonoid.toGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
      | (letI := UniqueFactorizationMonoid.toNormalizedGCDMonoid (mv_poly_ring_weighted_homogeneity_frobenius_approximation p); exact inferInstance)
  obtain ⟨s, w, n, c', -, hs, h_posdef, h_s_q_le_eta⟩ := h_ae_linear
  by_cases hu0 : u = 0
  · have hh : IsUnit h := hu (by rw [hu0]; exact dvd_zero h) dvd_rfl
    exact (hh.pow _).dvd
  have key : (∑ i ∈ Finset.range (T + 1), Polynomial.C (s * c i) * Polynomial.X ^ i -
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (u ^ T * c' i) * Polynomial.X ^ i : poly_over_mv_poly p) = 0 := by
    apply linear_substitution_injective_on_polys (v := v) hu0
    simp only [Polynomial.comp, Polynomial.eval₂_sub, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval₂_X_pow, map_mul, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← hc, ← h_s_q_le_eta]
    ring
  have hj' := congrArg (fun P : poly_over_mv_poly p => P.coeff j) key
  simp only [Polynomial.coeff_sub, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range, Polynomial.coeff_zero] at hj'
  rw [if_pos (Nat.lt_succ_of_le hj), sub_eq_zero] at hj'
  have log_height_division_bound : h ^ (r - p * j) ∣ s * c j := by
    rw [hj']
    split_ifs
    · exact Dvd.dvd.mul_left (h_posdef j) _
    · exact dvd_zero _
  exact relprime_power_divisibility (r - p * j) hs log_height_division_bound

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
