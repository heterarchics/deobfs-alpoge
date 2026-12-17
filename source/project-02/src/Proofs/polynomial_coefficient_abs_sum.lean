import Proofs.nat_size_typeclass

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding.mv_poly_coeff_nat_abs_sum

open MvPolynomial
open scoped Classical

variable {σ τ : Type}

def edge_length (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem mv_polynomial_degree_decomposition (p : MvPolynomial σ ℤ) : mv_poly_size p = p.totalDegree + edge_length p := rfl

theorem rank_eq_witness_rank (p : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    edge_length p = ∑ m ∈ S, (p.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm]; rfl

theorem ceil_div_offset_succ_mul (p q : MvPolynomial σ ℤ) : edge_length (p + q) ≤ edge_length p + edge_length q := by
  rw [rank_eq_witness_rank (p + q) support_add, rank_eq_witness_rank p (S := p.support ∪ q.support) Finset.subset_union_left,
    rank_eq_witness_rank q (S := p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem nat_abs_sum_neg_eq (p : MvPolynomial σ ℤ) : edge_length (-p) = edge_length p := by
  rw [rank_eq_witness_rank (-p) (S := p.support) (by rw [support_neg])]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, Int.natAbs_neg]

theorem nat_abs_sum_sub_le_mv_poly_coeff_nat_abs_sum (p q : MvPolynomial σ ℤ) : edge_length (p - q) ≤ edge_length p + edge_length q := by
  rw [sub_eq_add_neg, ← nat_abs_sum_neg_eq q]
  exact ceil_div_offset_succ_mul _ _

theorem nat_abs_sum_monomial_eq (m : σ →₀ ℕ) (a : ℤ) : edge_length (monomial m a) = a.natAbs := by
  rw [rank_eq_witness_rank _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem nat_abs_sum_finset_sum_le_mv_poly_coeff_nat_abs_sum {κ : Type} (S : Finset κ) (f : κ → MvPolynomial σ ℤ) : edge_length (∑ i ∈ S, f i) ≤ ∑ i ∈ S, edge_length (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [edge_length]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (ceil_div_offset_succ_mul _ _).trans (Nat.add_le_add_left ih _)

theorem nat_abs_sum_X_eq_one (i : σ) : edge_length (X i : MvPolynomial σ ℤ) = 1 := nat_abs_sum_monomial_eq _ _

theorem nat_abs_sum_X_mul_X_eq_one (i j : σ) : edge_length (X i * X j : MvPolynomial σ ℤ) = 1 := by
  rw [X, X, monomial_mul_monomial, nat_abs_sum_monomial_eq]
  rfl

theorem nat_abs_sum_rename_le_mv_poly_coeff_nat_abs_sum (f : σ → τ) (p : MvPolynomial σ ℤ) : edge_length (rename f p) ≤ edge_length p := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact (nat_abs_sum_finset_sum_le_mv_poly_coeff_nat_abs_sum _ _).trans (Finset.sum_le_sum fun m _ => by rw [rename_monomial, nat_abs_sum_monomial_eq])

theorem height_rename_le_mv_poly_coeff_nat_abs_sum (f : σ → τ) (p : MvPolynomial σ ℤ) : mv_poly_size (rename f p) ≤ mv_poly_size p :=
  Nat.add_le_add (totalDegree_rename_le f p) (nat_abs_sum_rename_le_mv_poly_coeff_nat_abs_sum f p)

theorem nat_abs_sum_pderiv_le (i : σ) (p : MvPolynomial σ ℤ) : edge_length (pderiv i p) ≤ edge_length p * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (nat_abs_sum_finset_sum_le_mv_poly_coeff_nat_abs_sum _ _).trans ?_
  rw [edge_length, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, nat_abs_sum_monomial_eq, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i m).trans (le_totalDegree hm))

theorem height_sub_le (p q : MvPolynomial σ ℤ) : mv_poly_size (p - q) ≤ mv_poly_size p + mv_poly_size q := by
  have h1 := totalDegree_sub p q
  have h2 := nat_abs_sum_sub_le_mv_poly_coeff_nat_abs_sum p q
  rw [mv_polynomial_degree_decomposition, mv_polynomial_degree_decomposition, mv_polynomial_degree_decomposition]
  omega

theorem height_X_eq_two (i : σ) : mv_poly_size (X i : MvPolynomial σ ℤ) = 2 := by rw [mv_polynomial_degree_decomposition, totalDegree_X, nat_abs_sum_X_eq_one]

theorem height_X_mul_X_le_three (i j : σ) : mv_poly_size (X i * X j : MvPolynomial σ ℤ) ≤ 3 := by
  have h := totalDegree_mul (X i : MvPolynomial σ ℤ) (X j)
  rw [totalDegree_X, totalDegree_X] at h
  rw [mv_polynomial_degree_decomposition, nat_abs_sum_X_mul_X_eq_one]
  omega

end bounded_height_framework.algebraic_independence_bounding.mv_poly_coeff_nat_abs_sum
