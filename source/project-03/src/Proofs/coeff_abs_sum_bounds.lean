module
public import Proofs.height_bound_pigeonhole

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.size_bound_class

section approximation_condition_weighted_triple_approximation
open MvPolynomial

private def mv_poly_nat_abs_sum {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_on_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : mv_poly_nat_abs_sum P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold mv_poly_nat_abs_sum
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mv_poly_nat_abs_sum (P + Q) ≤ mv_poly_nat_abs_sum P + mv_poly_nat_abs_sum Q := by
  classical
  rw [coeff_sum_eq_on_support_subset (P + Q) (S := P.support ∪ Q.support) support_add,
    coeff_sum_eq_on_support_subset P Finset.subset_union_left, coeff_sum_eq_on_support_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_nat_abs_coeffs_neg {σ : Type} (P : MvPolynomial σ ℤ) : mv_poly_nat_abs_sum (-P) = mv_poly_nat_abs_sum P := by
  simp [mv_poly_nat_abs_sum, support_neg]

private theorem norm_monomial {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : mv_poly_nat_abs_sum (monomial s c) = c.natAbs := by
  classical
  rw [coeff_sum_eq_on_support_subset _ (S := {s}) support_monomial_subset]
  simp

private theorem nat_abs_sum_submultiplicative {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mv_poly_nat_abs_sum (P * Q) ≤ mv_poly_nat_abs_sum P * mv_poly_nat_abs_sum Q := by
  have hz : mv_poly_nat_abs_sum (0 : MvPolynomial σ ℤ) = 0 := by simp [mv_poly_nat_abs_sum]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive mv_poly_nat_abs_sum hz.le mvpoly_coeff_sum_triangle _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive mv_poly_nat_abs_sum hz.le mvpoly_coeff_sum_triangle _ _).trans ?_
  simp only [monomial_mul_monomial, norm_monomial, Int.natAbs_mul]
  rw [mv_poly_nat_abs_sum, mv_poly_nat_abs_sum, Finset.sum_mul_sum]

private theorem coeff_bound_zero_coefficient_bound_shift {σ : Type} (b : ℕ) : main_estimates_and_descent b (0 : MvPolynomial σ ℤ) := by
  simp [main_estimates_and_descent]

private theorem height_bound_difference_product {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : main_estimates_and_descent b P)
    (hc : main_estimates_and_descent b c) (hw : main_estimates_and_descent g w) : main_estimates_and_descent (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : mv_poly_nat_abs_sum (P - c * w) ≤ mv_poly_nat_abs_sum P + mv_poly_nat_abs_sum c * mv_poly_nat_abs_sum w := by
      rw [sub_eq_add_neg]
      exact (mvpoly_coeff_sum_triangle _ _).trans (by rw [sum_nat_abs_coeffs_neg]; exact Nat.add_le_add_left (nat_abs_sum_submultiplicative _ _) _)
    have h2 : mv_poly_nat_abs_sum c * mv_poly_nat_abs_sum w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : mv_poly_nat_abs_sum P ≤ 2 ^ b := hP.2
    show mv_poly_nat_abs_sum (P - c * w) ≤ 2 ^ (b + g + 1)
    rw [pow_succ, pow_add]
    linarith

end approximation_condition_weighted_triple_approximation

open Polynomial

private theorem poly_mod_recurrence {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hd : 1 ≤ W.natDegree) (k : ℕ) :
    X ^ (k + 1) %ₘ W = X * (X ^ k %ₘ W) - C ((X ^ k %ₘ W).coeff (W.natDegree - 1)) * W := by
  set r := X ^ k %ₘ W with hr
  set c := r.coeff (W.natDegree - 1)
  have h_w_nonneg : W ≠ 0 := hW.ne_zero
  have hrd : r.degree < W.natDegree := by
    rw [← degree_eq_natDegree h_w_nonneg]; exact degree_modByMonic_lt _ hW
  have total_coeff_degree : (X * r - C c * W).degree < W.degree := by
    rw [degree_eq_natDegree h_w_nonneg, degree_lt_iff_coeff_zero]
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases hm.lt_or_eq with hlt | heq
    · rw [coeff_eq_zero_of_degree_lt (hrd.trans_le (by exact_mod_cast (by omega : W.natDegree ≤ m))),
        coeff_eq_zero_of_natDegree_lt hlt]
      simp
    · have h1 : m = W.natDegree - 1 := by omega
      rw [← heq, ← Polynomial.leadingCoeff, hW.leadingCoeff, h1]
      simp [c]
  rw [← (modByMonic_eq_self_iff hW).mpr total_coeff_degree]
  refine modByMonic_eq_of_dvd_sub hW ⟨X * (X ^ k /ₘ W) + C c, ?_⟩
  have h := modByMonic_add_div (X ^ k) W
  rw [← hr] at h
  linear_combination (-X) * h

theorem coefficient_divisibility_mod_remainder_instance : coefficient_divisibility_mod_remainder := by
  intro σ g k W hW h_bound_91
  by_cases implies_sum_bounds : W = 1
  · subst implies_sum_bounds
    intro j
    simpa [modByMonic_one] using coeff_bound_zero_coefficient_bound_shift _
  have hd : 1 ≤ W.natDegree := by
    by_contra h
    exact implies_sum_bounds (hW.natDegree_eq_zero.mp (by omega))
  induction k with
  | zero =>
    intro j
    have h1 : (1 : Polynomial (MvPolynomial σ ℤ)) %ₘ W = 1 := by
      rw [modByMonic_eq_self_iff hW, degree_one, degree_eq_natDegree hW.ne_zero]
      exact_mod_cast (by omega : 0 < W.natDegree)
    rw [pow_zero, h1, coeff_one]
    split_ifs
    · simp [main_estimates_and_descent]
    · exact coeff_bound_zero_coefficient_bound_shift _
  | succ k ih =>
    intro j
    rw [poly_mod_recurrence hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine height_bound_difference_product ?_ (ih _) (h_bound_91 j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact coeff_bound_zero_coefficient_bound_shift _
    · rw [coeff_X_mul]; exact ih j

end bounded_height_framework.V.algebraic_independence_bounding.size_bound_class
