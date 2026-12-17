module

public import Proofs.subrelation_dominates
public import Proofs.entropy_valuation_growth
import Proofs.subexponential_approx

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]
variable {O : growth_class_entropy_decomposition_determinant_2} [Nonempty V]

theorem subexponential_approximation.divisible_sum {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type} [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, subexponential_approximation O (S i) (T i)) : subexponential_approximation O (∑ i, S i) (singletons_iInf T) :=
  OrderDual.order_sum_fintype_product_no_hS hT h

theorem valuation_class_entropy_decomposition_determinant_2.valuation_data_structure_bounded_ackermann_dependence_framework.le' {P : Type} {F : valuation_class_entropy_decomposition_determinant_2 P} (hF : F.valuation_data_structure_bounded_ackermann_dependence_framework O) {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (h : subexponential_approximation O S T) (y : V → P) : F.val (mk_valuation_data_entropy_decomposition_determinant S y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T y) := by
  rcases eq_or_ne S 0 with rfl | hS0
  · rw [F.zero]
    exact F.nonneg_s _
  obtain ⟨q, hq, hS⟩ := exists_positive_scalar_integral S
  have hq' : (q : ℚ) ≠ 0 := by positivity
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.subrelation_scalar_mult q) hS (smul_ne_zero hq' hS0) y

theorem subexponential_approximation.subspace_approximation_bound {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_2 V, F.valuation_data_structure_bounded_ackermann_dependence_framework O → F.val (mk_valuation_data_entropy_decomposition_determinant S id) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant T id)) : subexponential_approximation O S T := by
  inhabit V
  exact OrderDual.domination_from_valuations hT h0 h

end entropy_decomposition_determinant
