module
public import Proofs.polynomial_height_bound

@[expose] public section

namespace bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.conditions

open MvPolynomial

private lemma poly_coeff_l1_norm_extend_finset {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    sum_abs_coeffs_bounded_complexity_framework P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold sum_abs_coeffs_bounded_complexity_framework
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

theorem multivariate_polynomial_weight_subadditivity : mv_polynomial_weight_subadditive := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [poly_coeff_l1_norm_extend_finset (P + Q) (MvPolynomial.support_add),
    poly_coeff_l1_norm_extend_finset P hP, poly_coeff_l1_norm_extend_finset Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _

end bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.conditions
