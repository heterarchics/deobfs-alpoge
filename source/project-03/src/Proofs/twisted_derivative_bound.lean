module
public import Proofs.frobenius_weighted_homogeneity

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure

theorem iterate_reduce_E (h_lev_derivation : lev_and_derivation) {p : ℕ} [Fact p.Prime] {a b E : ℕ} {Q : poly_over_mv_poly p}
    (hQ : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b E Q) (k : ℕ) : weighted_homogeneous_degree_bound_weighted_homogeneity_frobenius_approximation p a b (E - k * a) ((twisted_derivative_operator p b)^[k] Q) := by
  induction k with
  | zero => simpa using hQ
  | succ k ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul, ← Nat.sub_sub]
    exact (h_lev_derivation p a b (E - k * a) _ 0).1 ih

theorem twisted_derivative_implies_det_bound (h_lev_derivation : lev_and_derivation) : weighted_homogeneous_det_bound_weighted_homogeneity_frobenius_approximation := by
  intro p _ a b E T Q hQ
  classical
  obtain ⟨w, hw⟩ : ∃ w : ℕ,
      w = (∑ k : Fin (T + 1), (E - (k : ℕ) * a)) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) := ⟨_, rfl⟩
  refine ⟨w, ?_, ?_⟩
  · rw [Matrix.det_apply']
    refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
    by_cases hP : ∏ i, iteration_coefficient_matrix p b T Q (σ i) i = 0
    · rw [hP, mul_zero]
      exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    have kernel_nonzero : ∀ i, iteration_coefficient_matrix p b T Q (σ i) i ≠ 0 := fun i => Finset.prod_ne_zero_iff.1 hP i (Finset.mem_univ i)
    have hle : ∀ i : Fin (T + 1), p * (a + b) * (i : ℕ) ≤ E - (σ i : ℕ) * a := fun i =>
      not_lt.1 fun hlt => kernel_nonzero i ((iterate_reduce_E h_lev_derivation hQ (σ i) i).2 hlt)
    have H_product_rule := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ (fun i => iteration_coefficient_matrix p b T Q (σ i) i)
      (fun i => (E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ)) fun i _ => (iterate_reduce_E h_lev_derivation hQ (σ i) i).1
    have hsum : (∑ i, ((E - (σ i : ℕ) * a) - p * (a + b) * (i : ℕ))) = w := by
      rw [Finset.sum_tsub_distrib _ (fun i _ => hle i),
        Equiv.sum_comp σ (fun k : Fin (T + 1) => E - (k : ℕ) * a), hw]
    rw [hsum] at H_product_rule
    have hC := (MvPolynomial.isWeightedHomogeneous_C (bounded_height_framework.diophantine_approximation_bounds_2.wt a b)
      (((Equiv.Perm.sign σ : ℤ) : base_ring_p p))).mul H_product_rule
    rw [zero_add, map_intCast] at hC
    exact hC
  · rw [hw, ← Fin.sum_univ_eq_sum_range (fun j => E - p * (a + b) * j)]
    calc _ ≤ (∑ _k : Fin (T + 1), E) - ∑ i : Fin (T + 1), p * (a + b) * (i : ℕ) :=
          Nat.sub_le_sub_right (Finset.sum_le_sum fun k _ => Nat.sub_le _ _) _
      _ ≤ ∑ j : Fin (T + 1), (E - p * (a + b) * (j : ℕ)) := by
        rw [tsub_le_iff_right, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun j _ => le_tsub_add

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
