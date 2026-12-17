module
public import Proofs.height_bound_pigeonhole

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.has_nat_size

section approximation_condition_weighted_triple_approximation
open MvPolynomial

private def sum_nat_abs_coeffs_height_bounds_transfer {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem l1_norm_support_subset {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : sum_nat_abs_coeffs_height_bounds_transfer P = ∑ a ∈ S, (P.coeff a).natAbs := by
  unfold sum_nat_abs_coeffs_height_bounds_transfer
  refine Finset.sum_subset h fun a _ ha => ?_
  simp [MvPolynomial.notMem_support_iff.mp ha]

private theorem mvpoly_coeff_sum_triangle {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  rw [l1_norm_support_subset (P + Q) (S := P.support ∪ Q.support) support_add,
    l1_norm_support_subset P Finset.subset_union_left, l1_norm_support_subset Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem l1_norm_neg {σ : Type} (P : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (-P) = sum_nat_abs_coeffs_height_bounds_transfer P := by
  simp [sum_nat_abs_coeffs_height_bounds_transfer, support_neg]

private theorem norm_monomial {σ : Type} (s : σ →₀ ℕ) (c : ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (monomial s c) = c.natAbs := by
  classical
  rw [l1_norm_support_subset _ (S := {s}) support_monomial_subset]
  simp

private theorem mv_polynomial_height_mul_le {σ : Type} (P Q : MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (P * Q) ≤ sum_nat_abs_coeffs_height_bounds_transfer P * sum_nat_abs_coeffs_height_bounds_transfer Q := by
  have hz : sum_nat_abs_coeffs_height_bounds_transfer (0 : MvPolynomial σ ℤ) = 0 := by simp [sum_nat_abs_coeffs_height_bounds_transfer]
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (Finset.le_sum_of_subadditive sum_nat_abs_coeffs_height_bounds_transfer hz.le mvpoly_coeff_sum_triangle _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ => Finset.le_sum_of_subadditive sum_nat_abs_coeffs_height_bounds_transfer hz.le mvpoly_coeff_sum_triangle _ _).trans ?_
  simp only [monomial_mul_monomial, norm_monomial, Int.natAbs_mul]
  rw [sum_nat_abs_coeffs_height_bounds_transfer, sum_nat_abs_coeffs_height_bounds_transfer, Finset.sum_mul_sum]

private theorem zero_polynomial_satisfies_property {σ : Type} (b : ℕ) : bounded_height_number_field_structure b (0 : MvPolynomial σ ℤ) := by
  simp [bounded_height_number_field_structure]

private theorem height_bound_difference_product {σ : Type} {b g : ℕ} {P c w : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure b P)
    (hc : bounded_height_number_field_structure b c) (hw : bounded_height_number_field_structure g w) : bounded_height_number_field_structure (b + g + 1) (P - c * w) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (by have := hP.1; omega) ?_), ?_⟩
  · exact (totalDegree_mul _ _).trans (by have := hc.1; have := hw.1; omega)
  · have h1 : sum_nat_abs_coeffs_height_bounds_transfer (P - c * w) ≤ sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer c * sum_nat_abs_coeffs_height_bounds_transfer w := by
      rw [sub_eq_add_neg]
      exact (mvpoly_coeff_sum_triangle _ _).trans (by rw [l1_norm_neg]; exact Nat.add_le_add_left (mv_polynomial_height_mul_le _ _) _)
    have h2 : sum_nat_abs_coeffs_height_bounds_transfer c * sum_nat_abs_coeffs_height_bounds_transfer w ≤ 2 ^ b * 2 ^ g := Nat.mul_le_mul hc.2 hw.2
    have h3 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    have h4 : 2 ^ b ≤ 2 ^ b * 2 ^ g := Nat.le_mul_of_pos_right _ h3
    have h5 : sum_nat_abs_coeffs_height_bounds_transfer P ≤ 2 ^ b := hP.2
    show sum_nat_abs_coeffs_height_bounds_transfer (P - c * w) ≤ 2 ^ (b + g + 1)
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
  intro σ g k W hW h_bound_99
  by_cases implies_sum_bounds : W = 1
  · subst implies_sum_bounds
    intro j
    simpa [modByMonic_one] using zero_polynomial_satisfies_property _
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
    · simp [bounded_height_number_field_structure]
    · exact zero_polynomial_satisfies_property _
  | succ k ih =>
    intro j
    rw [poly_mod_recurrence hW hd, coeff_sub, coeff_C_mul]
    have hb : (g + 1) * (k + 1) = (g + 1) * k + g + 1 := by ring
    rw [hb]
    refine height_bound_difference_product ?_ (ih _) (h_bound_99 j)
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact zero_polynomial_satisfies_property _
    · rw [coeff_X_mul]; exact ih j

end bounded_height_framework.V.algebraic_independence_bounding.has_nat_size
