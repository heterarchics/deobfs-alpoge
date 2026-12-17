module
public import Proofs.polynomial_height_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data

open MvPolynomial

namespace coefficient_nat_abs_sum_bounds

private lemma nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors {σ : Type} (P : MvPolynomial σ ℤ)
    {s : Finset (σ →₀ ℕ)} (hs : P.support ⊆ s) :
    polynomial_coefficient_norm P = ∑ a ∈ s, (P.coeff a).natAbs := by
  unfold polynomial_coefficient_norm
  refine Finset.sum_subset hs ?_
  intro a _ ha
  simp [MvPolynomial.notMem_support_iff.mp ha]

private lemma nat_abs_sum_add_le_number_field_approximation_and_witt_vectors {σ : Type} (P Q : MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (P + Q) ≤ polynomial_coefficient_norm P + polynomial_coefficient_norm Q := by
  classical
  have hP : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have hQ : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors (P + Q) (MvPolynomial.support_add),
    nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors P hP, nat_abs_sum_eq_finset_sum_number_field_approximation_and_witt_vectors Q hQ, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  exact (congrArg Int.natAbs (by simp : (P + Q).coeff a = P.coeff a + Q.coeff a)).le.trans
    (Int.natAbs_add_le _ _)

private lemma sum_le_algebraic_independence_bounding {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polynomial_coefficient_norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polynomial_coefficient_norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomial_coefficient_norm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nat_abs_sum_add_le_number_field_approximation_and_witt_vectors _ _).trans (Nat.add_le_add_left ih _)

private lemma monomial_weight_bounded_by_coefficient {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    polynomial_coefficient_norm (monomial m c) ≤ c.natAbs := by
  classical
  unfold polynomial_coefficient_norm
  rw [MvPolynomial.support_monomial]
  split_ifs with h
  · simp
  · simp

end coefficient_nat_abs_sum_bounds

open coefficient_nat_abs_sum_bounds in
theorem polynomial_height_multiplicativity_bound : coefficient_nat_abs_sum_bounds := by
  intro σ P Q
  classical
  have hPQ : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  rw [hPQ]
  calc polynomial_coefficient_norm (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b))
      ≤ ∑ a ∈ P.support, polynomial_coefficient_norm (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        sum_le_algebraic_independence_bounding _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine Finset.sum_le_sum fun a _ => (sum_le_algebraic_independence_bounding _ _).trans ?_
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Int.natAbs_mul]
        exact monomial_weight_bounded_by_coefficient _ _
    _ = polynomial_coefficient_norm P * polynomial_coefficient_norm Q := by
        rw [polynomial_coefficient_norm, polynomial_coefficient_norm, Finset.sum_mul_sum]

end bounded_height_framework.elliptic_curve_height_bounds_2.equal_sums_powers_main.field_extension_data
