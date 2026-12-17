module

public import Proofs.integral_dep_radical_surj

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

theorem is_integral_closure_weighted_homogeneous : integral_dep_implies_radical_claim := by
  rintro A _ J x ⟨p, hm, hc, he⟩
  refine ⟨p.natDegree, ?_⟩
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul] at he
  rw [eq_neg_of_add_eq_zero_right he]
  refine J.neg_mem (J.sum_mem fun i hi => J.mul_mem_right _ ?_)
  exact Ideal.pow_le_self (by simp at hi; omega) (hc i)

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
