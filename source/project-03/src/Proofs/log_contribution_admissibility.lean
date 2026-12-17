module
public import Proofs.diophantine_complexity_bounds_4

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2

theorem bound_on_opaque_function (r : ℕ) (S : Finset ℕ) (m : ℤ) :
    defect_sum r m ≤ remaining_log_contribution S m + (r : ℝ) * sum_logs_of_set S := by
  unfold defect_sum remaining_log_contribution sum_logs_of_set
  rw [← Finset.sum_filter_add_sum_filter_not m.natAbs.primeFactors (· ∈ S), Finset.sdiff_eq_filter,
    Finset.mul_sum, add_comm (∑ l ∈ m.natAbs.primeFactors.filter (· ∉ S), _)]
  gcongr ?_ + ?_
  · calc ∑ l ∈ m.natAbs.primeFactors.filter (· ∈ S),
          ((min r (m.natAbs.factorization l) : ℕ) : ℝ) * Real.log l
        ≤ ∑ l ∈ m.natAbs.primeFactors.filter (· ∈ S), (r : ℝ) * Real.log l :=
          Finset.sum_le_sum fun l _ =>
            mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left _ _) (Real.log_natCast_nonneg l)
      _ ≤ ∑ l ∈ S, (r : ℝ) * Real.log l :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun l hl => (Finset.mem_filter.1 hl).2)
            fun l _ _ => mul_nonneg (Nat.cast_nonneg r) (Real.log_natCast_nonneg l)
  · exact Finset.sum_le_sum fun l _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right _ _) (Real.log_natCast_nonneg l)

theorem admissibility_implies_coverage_diophantine_approximation_bounds_3_3 : admissibility_implies_coverage_diophantine_approximation_bounds_3_2 := by
  intro adm C hC n d t hn hd κ hκ F hF S _ x y hxy hm hH
  exact (hC n d t hn hd κ hκ F hF x y hxy hm hH).trans_le (bound_on_opaque_function _ _ _)

end bounded_height_framework.diophantine_approximation_bounds_2
