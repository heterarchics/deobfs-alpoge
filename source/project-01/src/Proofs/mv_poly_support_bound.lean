module
public import Proofs.modified_derivative_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.four_distinct_indices
open Module NumberField diophantine_approximation_height_bounds

namespace mv_poly_support_cardinality

theorem multivariate_polynomial_support_card_bound {ι R : Type} [Fintype ι] [CommSemiring R] {n : ℕ} (q : MvPolynomial ι R)
    (hq : q.totalDegree ≤ n) : q.support.card ≤ (n + 1) ^ Fintype.card ι := by
  classical
  have hsub : q.support ⊆ (Fintype.piFinset fun _ : ι => Finset.range (n + 1)).map
      Finsupp.equivFunOnFinite.symm.toEmbedding := by
    intro m hm
    refine Finset.mem_map.2 ⟨m, Fintype.mem_piFinset.2 fun i => ?_, by simp⟩
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    refine le_trans ?_ ((MvPolynomial.le_totalDegree hm).trans hq)
    show m i ≤ ∑ j ∈ m.support, m j
    by_cases hi : i ∈ m.support
    · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.1 hi]
      exact Nat.zero_le _
  refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
  simp

end mv_poly_support_cardinality

end bounded_height_framework_2.V.four_distinct_indices
