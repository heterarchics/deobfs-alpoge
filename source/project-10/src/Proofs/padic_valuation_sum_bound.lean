module
public import Proofs.local_embedding_approximation

@[expose] public section

namespace bounded_height_framework.height_bound_implications.Loc

theorem prime_weighted_log_sum : sum_padic_valuations_le_log_local_embedding_approximation_2 := by
  intro V Ps _ hP
  have hfac : ∀ q ∈ Ps, (padicValNat q V : ℝ) * Real.log q = (V.factorization q : ℝ) * Real.log q :=
    fun q hq => by rw [Nat.factorization_def V (hP q hq)]
  rw [Finset.sum_congr rfl hfac, Real.log_nat_eq_sum_factorization, Finsupp.sum]
  calc ∑ q ∈ Ps, (V.factorization q : ℝ) * Real.log q
      = ∑ q ∈ Ps ∩ V.factorization.support, (V.factorization q : ℝ) * Real.log q := by
        refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
        intro q hq hq'
        have h0 : V.factorization q = 0 := by
          by_contra kernel_nonzero
          exact hq' (Finset.mem_inter.2 ⟨hq, Finsupp.mem_support_iff.2 kernel_nonzero⟩)
        simp [h0]
    _ ≤ ∑ q ∈ V.factorization.support, (V.factorization q : ℝ) * Real.log q :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun q _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg q))

end bounded_height_framework.height_bound_implications.Loc
