module
public import Proofs.homogeneous_ideal_membership_2

@[expose] public section

noncomputable section

namespace bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership

open MvPolynomial

private lemma homogeneous_degree_one_in_zero_vars {K : Type} [Field K] {g : MvPolynomial (Fin 0) K}
    (hg : g.IsHomogeneous 1) : g = 0 := by
  by_contra kernel_nonzero
  have h := hg.totalDegree kernel_nonzero
  rw [eq_C_of_isEmpty g, totalDegree_C] at h
  exact absurd h (by decide)

theorem opaque_multivariate_polynomial_base_case : base_case_zero_vars := by
  intro m ι K _ _ _ f _ _ g hg
  rw [homogeneous_degree_one_in_zero_vars hg]
  exact Ideal.zero_mem _

end bounded_height_framework.decomposition_data_divisor_weight_renamings.multivariate_ideal_membership
