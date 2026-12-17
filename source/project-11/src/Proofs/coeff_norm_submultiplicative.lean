import Proofs.mv_polynomial_l1_norm
import Mathlib.Algebra.MvPolynomial.PDeriv

section

noncomputable section
namespace multivariate_polynomial_homogeneous.height_bound_framework_3.coefficient_norm
open MvPolynomial

namespace coeff_nat_abs_norm

variable {σ : Type}

theorem nat_abs_sum_support_formula (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ)) (h : P.support ⊆ s) :
    multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [notMem_support_iff.mp ha]

theorem mv_polynomial_l1_norm_zero : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (0 : MvPolynomial σ ℤ) = 0 := by
  simp [multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height]

theorem coeff_nat_abs_add_le (P Q : MvPolynomial σ ℤ) : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (P + Q) ≤ multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P + multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height Q :=
    by
  classical
  rw [nat_abs_sum_support_formula (P + Q) (P.support ∪ Q.support) support_add,
    nat_abs_sum_support_formula P (P.support ∪ Q.support) Finset.subset_union_left,
    nat_abs_sum_support_formula Q (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem coeff_nat_abs_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mv_polynomial_l1_norm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_nat_abs_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_nat_abs_monomial (m : σ →₀ ℕ) (c : ℤ) : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mv_polynomial_l1_norm_zero]
  · simp [multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height, support_monomial, hc]

theorem coeff_nat_abs_mul_le (P Q : MvPolynomial σ ℤ) : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (P * Q) ≤ multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P * multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height Q :=
    by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (coeff_nat_abs_finset_sum_le _ _).trans ?_
  unfold multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (coeff_nat_abs_finset_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, coeff_nat_abs_monomial, Int.natAbs_mul]

theorem coeff_nat_abs_one : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, ← monomial_zero', coeff_nat_abs_monomial]
  rfl

theorem coeff_nat_abs_finset_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeff_nat_abs_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (coeff_nat_abs_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem coeff_nat_abs_pow_le (P : MvPolynomial σ ℤ) (n : ℕ) : multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (P ^ n) ≤ multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P ^ n := by
  simpa using coeff_nat_abs_finset_prod_le (Finset.range n) fun _ => P

theorem support_exponent_le_total_degree_polynomial_l1_norm_height (P : MvPolynomial σ ℤ) {a : σ →₀ ℕ} (ha : a ∈ P.support) (i : σ) :
    a i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (le_totalDegree ha)
  by_cases hi : i ∈ a.support
  · exact Finset.single_le_sum (f := fun j => a j) (fun _ _ => Nat.zero_le _) hi
  · simp [Finsupp.notMem_support_iff.mp hi]

theorem pderiv_total_degree_le_coeff_nat_abs_norm (P : MvPolynomial σ ℤ) (i : σ) : (pderiv i P).totalDegree ≤
    P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

theorem max_coeff_pderiv_le (P : MvPolynomial σ ℤ) (i : σ) :
    multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height (pderiv i P) ≤ P.totalDegree * multivariate_polynomial_homogeneous.mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_nat_abs_finset_sum_le _ _).trans ?_
  change _ ≤ P.totalDegree * ∑ a ∈ P.support, (P.coeff a).natAbs
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, coeff_nat_abs_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ (support_exponent_le_total_degree_polynomial_l1_norm_height P ha i)

variable {τ : Type}

end coeff_nat_abs_norm

end multivariate_polynomial_homogeneous.height_bound_framework_3.coefficient_norm
