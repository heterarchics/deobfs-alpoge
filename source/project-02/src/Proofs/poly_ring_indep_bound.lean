import Proofs.weighted_normal_form

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support

theorem polynomial_ring_indep_bound_main : polynomial_ring_indep_bound := by
  intro L σ _ _ v frame_derivative_formula
  have h := frame_derivative_formula.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end bounded_height_framework.weighted_degree_support
