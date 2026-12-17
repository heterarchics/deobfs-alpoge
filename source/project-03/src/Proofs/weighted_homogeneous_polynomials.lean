module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure

private theorem mv_polynomial_pow_weighted_homogeneous {σ R : Type} [CommSemiring R] {w : σ → ℕ}
    {φ : MvPolynomial σ R} {m : ℕ} (h : φ.IsWeightedHomogeneous w m) (n : ℕ) :
    (φ ^ n).IsWeightedHomogeneous w (n * m) := by
  induction n with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_one (σ := σ) (R := R) w
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h

private theorem energy_time_rearrangement_identity (E T w P j k : ℕ) (hjk : j ≤ k) (h_length_bound_4 : k ≤ T) (hE : P * k ≤ E) :
    E + T * w - j * (w + P) = E - P * k + (T - k) * w + (k - j) * (w + P) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = j + d := ⟨k - j, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, T = j + d + e := ⟨T - (j + d), by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f, E = P * (j + d) + f := ⟨E - P * (j + d), (Nat.add_sub_cancel' hE).symm⟩
  simp only [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

theorem weighted_homogeneous_polynomial_expansion_holds : weighted_homogeneous_polynomial_expansion := by
  intro p _ a b E T unit_of_not_dvd u v Q hQ
  obtain ⟨saturation_connectedness_transfer, h_matrix_eq_5⟩ : ∃ saturation_connectedness_transfer : poly_over_mv_poly p, saturation_connectedness_transfer = ∑ k ∈ Finset.range (T + 1),
      Polynomial.C (Q.coeff k * u ^ (T - k)) * (Polynomial.X + Polynomial.C (-v)) ^ k := ⟨_, rfl⟩
  have total_coeff_degree : saturation_connectedness_transfer.natDegree < T + 1 := by
    rw [h_matrix_eq_5]
    refine Nat.lt_succ_of_le (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_)
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_pow_le.trans ?_)
    rw [Polynomial.natDegree_X_add_C, mul_one]
    exact hk'
  refine ⟨saturation_connectedness_transfer.coeff, ?_, ?_⟩
  · have hcomp : Polynomial.eval₂ Polynomial.C (Polynomial.C u * Polynomial.X + Polynomial.C v) saturation_connectedness_transfer =
        ∑ j ∈ Finset.range (T + 1), Polynomial.C (saturation_connectedness_transfer.coeff j) *
          (Polynomial.C u * Polynomial.X + Polynomial.C v) ^ j :=
      Polynomial.eval₂_eq_sum_range' _ total_coeff_degree _
    rw [← hcomp, h_matrix_eq_5]
    simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
      Polynomial.eval₂_add, Polynomial.eval₂_X]
    conv_lhs => rw [Q.as_sum_range' (T + 1) (Nat.lt_succ_of_le hQ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_neg, add_neg_cancel_right, mul_pow,
      ← pow_sub_mul_pow u hk']
    simp only [map_mul, map_pow]
    ring
  · intro poly_eval_hypothesis hu boolean_component_weight j
    have v_none_eq_x : (-v).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) (unit_of_not_dvd + p * (a + b)) :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule (base_ring_p p) _ _ _).1
        (neg_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (base_ring_p p) _ _ _).2 boolean_component_weight))
    rw [← MvPolynomial.mem_weightedHomogeneousSubmodule, h_matrix_eq_5, Polynomial.finset_sum_coeff]
    refine Submodule.sum_mem _ fun k hk => ?_
    have h_length_bound_4 : k ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    by_cases hjk : j ≤ k
    · by_cases hE : E < p * (a + b) * k
      · rw [(poly_eval_hypothesis k).2 hE, zero_mul, zero_mul]
        exact Submodule.zero_mem _
      · rw [MvPolynomial.mem_weightedHomogeneousSubmodule,
          energy_time_rearrangement_identity E T unit_of_not_dvd (p * (a + b)) j k hjk h_length_bound_4 (Nat.le_of_not_lt hE)]
        have h3 : ((-v) ^ (k - j) * ((k.choose j : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p)).IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b)
            ((k - j) * (unit_of_not_dvd + p * (a + b))) := by
          have hm := nsmul_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule (base_ring_p p) _ _ _).2
            (mv_polynomial_pow_weighted_homogeneous v_none_eq_x (k - j))) (k.choose j)
          rw [MvPolynomial.mem_weightedHomogeneousSubmodule, nsmul_eq_mul,
            mul_comm ((k.choose j : ℕ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation p) _] at hm
          exact hm
        exact (((poly_eval_hypothesis k).1).mul (mv_polynomial_pow_weighted_homogeneous hu (T - k))).mul h3
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero]
      exact Submodule.zero_mem _

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
