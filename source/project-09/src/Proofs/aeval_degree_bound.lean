import Proofs.nonarchimedean_coeff_bounds_2

noncomputable section
namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
open MvPolynomial

namespace aeval_degree_bound

theorem aeval_preserves_total_degree {σ ι R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (g : σ → MvPolynomial ι A) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))

end aeval_degree_bound

theorem degree_bound_statement_holds : aeval_degree_bound := by
  intro κ τ F _ _ _ _ _ c z n S s r e hD i
  refine (aeval_degree_bound.aeval_preserves_total_degree _ (fun l => ?_) _).trans
    (S.small _ ((hD (e i).1).mpr (e i).2)).2.1
  rcases l with k | t
  · simp [totalDegree_C]
  · by_cases h : t = s
    · simp [h]
    · simp [h, totalDegree_X]

end bounded_height_framework.decomposition_data_divisor_weight_renamings.nonarchimedean_coefficient_bounds
