module
public import Proofs.polynomial_height_bound

@[expose] public section

namespace bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.basis_structure

open MvPolynomial

private lemma nat_abs_sum_eq_over_finset {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    polynomial_coefficient_norm P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold polynomial_coefficient_norm
  refine Finset.sum_subset h ?_
  intro a _ ha
  rw [MvPolynomial.notMem_support_iff.mp ha, Int.natAbs_zero]

theorem multivariate_polynomial_weight_subadditivity : mv_polynomial_weight_subadditive := by
  intro σ P Q
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [nat_abs_sum_eq_over_finset (P + Q) (MvPolynomial.support_add),
    nat_abs_sum_eq_over_finset P hP, nat_abs_sum_eq_over_finset Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have hsum : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [hsum]
  exact Int.natAbs_add_le _ _

end bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.basis_structure
