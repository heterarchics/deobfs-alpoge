import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Nat

section

namespace multivariate_polynomial_homogeneous
open MvPolynomial

variable {σ : Type}

def mv_polynomial_l1_norm_polynomial_l1_norm_height (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem monomial_total_degree_le_sum (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e :=
  totalDegree_monomial_le m c

private theorem nat_abs_sum_support_formula {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mv_polynomial_l1_norm_polynomial_l1_norm_height P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by simp [notMem_support_iff.mp hm]

theorem coeff_nat_abs_add_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P + Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P + mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  classical
  rw [nat_abs_sum_support_formula support_add, nat_abs_sum_support_formula Finset.subset_union_left,
    nat_abs_sum_support_formula Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

theorem mv_polynomial_l1_norm_neg (P : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (-P) = mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  simp [mv_polynomial_l1_norm_polynomial_l1_norm_height]

theorem coeff_nat_abs_monomial (m : σ →₀ ℕ) (c : ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (monomial m c) = c.natAbs := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · simp [mv_polynomial_l1_norm_polynomial_l1_norm_height]
  · simp [mv_polynomial_l1_norm_polynomial_l1_norm_height, support_monomial, hc]

theorem mv_polynomial_l1_norm_zero : mv_polynomial_l1_norm_polynomial_l1_norm_height (0 : MvPolynomial σ ℤ) = 0 := by
  simp [mv_polynomial_l1_norm_polynomial_l1_norm_height]

theorem coeff_nat_abs_one : mv_polynomial_l1_norm_polynomial_l1_norm_height (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, coeff_nat_abs_monomial, Int.natAbs_one]

theorem coeff_nat_abs_finset_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mv_polynomial_l1_norm_polynomial_l1_norm_height (f j) :=
  Finset.le_sum_of_subadditive mv_polynomial_l1_norm_polynomial_l1_norm_height mv_polynomial_l1_norm_zero.le coeff_nat_abs_add_le s f

theorem coeff_nat_abs_mul_le (P Q : MvPolynomial σ ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P * Q) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P * mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
  calc mv_polynomial_l1_norm_polynomial_l1_norm_height (P * Q)
      = mv_polynomial_l1_norm_polynomial_l1_norm_height (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (coeff_nat_abs_finset_sum_le _ _).trans <| Finset.sum_le_sum fun a _ =>
          (coeff_nat_abs_finset_sum_le _ _).trans_eq <| by simp_rw [coeff_nat_abs_monomial]
    _ = mv_polynomial_l1_norm_polynomial_l1_norm_height P * mv_polynomial_l1_norm_polynomial_l1_norm_height Q := by
        simp_rw [mv_polynomial_l1_norm_polynomial_l1_norm_height, Finset.sum_mul_sum, Int.natAbs_mul]

theorem coeff_nat_abs_pow_le (P : MvPolynomial σ ℤ) (k : ℕ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (P ^ k) ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P ^ k := by
  induction k with
  | zero => simp [coeff_nat_abs_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (coeff_nat_abs_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coeff_nat_abs_finset_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mv_polynomial_l1_norm_polynomial_l1_norm_height (∏ j ∈ s, f j) ≤ ∏ j ∈ s, mv_polynomial_l1_norm_polynomial_l1_norm_height (f j) :=
  Finset.le_prod_of_submultiplicative mv_polynomial_l1_norm_polynomial_l1_norm_height coeff_nat_abs_one.le coeff_nat_abs_mul_le s f

theorem nat_le_pow_self_multivariate_polynomial_homogeneous {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b :=
  (Nat.lt_pow_self hX).le

theorem nat_abs_sum_C_multivariate_polynomial_homogeneous (c : ℤ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, coeff_nat_abs_monomial]

theorem nat_abs_sum_X (i : σ) : mv_polynomial_l1_norm_polynomial_l1_norm_height (X i : MvPolynomial σ ℤ) = 1 :=
  coeff_nat_abs_monomial _ 1

end multivariate_polynomial_homogeneous
