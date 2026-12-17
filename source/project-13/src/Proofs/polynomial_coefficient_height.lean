import Proofs.field_extension_transfer
import Proofs.height_bound_system

section

noncomputable section
namespace bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V.algebraic_independence_bounding

namespace coefficient_sum_height_bounds

def sum_nat_abs_coeffs_height_bounds_transfer {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem nat_abs_sum_coeff_support_subset {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    sum_nat_abs_coeffs_height_bounds_transfer P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem height_add_le_coefficient_sum_height_bounds {σ : Type} (P Q : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (P + Q) ≤
    sum_nat_abs_coeffs_height_bounds_transfer P + sum_nat_abs_coeffs_height_bounds_transfer Q := by
  classical
  rw [nat_abs_sum_coeff_support_subset (P + Q) _ support_add, nat_abs_sum_coeff_support_subset P (P.support ∪ Q.support)
    Finset.subset_union_left, nat_abs_sum_coeff_support_subset Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem height_sum_le_sum_height_field_jacobian_criterion_main {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    sum_nat_abs_coeffs_height_bounds_transfer (∑ i ∈ s, f i) ≤ ∑ i ∈ s, sum_nat_abs_coeffs_height_bounds_transfer (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeffs_height_bounds_transfer]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (height_add_le_coefficient_sum_height_bounds _ _).trans (Nat.add_le_add_left ih _)

theorem sum_abs_coeffs_monomial_coefficient_sum_height_bounds {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (monomial m c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, sum_nat_abs_coeffs_height_bounds_transfer]
  · simp [sum_nat_abs_coeffs_height_bounds_transfer, support_monomial, hc]

theorem sum_abs_coeffs_neg_coefficient_sum_height_bounds {σ : Type} (P : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (-P) = sum_nat_abs_coeffs_height_bounds_transfer P := by
  simp [sum_nat_abs_coeffs_height_bounds_transfer, support_neg]

theorem height_rename_le_field_jacobian_criterion_main {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) : sum_nat_abs_coeffs_height_bounds_transfer (rename e P) ≤
    sum_nat_abs_coeffs_height_bounds_transfer P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (height_sum_le_sum_height_field_jacobian_criterion_main _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, sum_abs_coeffs_monomial_coefficient_sum_height_bounds]

theorem height_rename_preserves {σ τ : Type} {g : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) :
    main_estimates_and_descent g (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (height_rename_le_field_jacobian_criterion_main e P).trans h.2⟩

theorem height_bound_neg {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (h : main_estimates_and_descent g P) : main_estimates_and_descent g (-P) :=
  ⟨(totalDegree_neg P).le.trans h.1, (sum_abs_coeffs_neg_coefficient_sum_height_bounds P).le.trans h.2⟩

end coefficient_sum_height_bounds

end bounded_height_framework.V.algebraic_independence_bounding.height_bound_implication_chain
