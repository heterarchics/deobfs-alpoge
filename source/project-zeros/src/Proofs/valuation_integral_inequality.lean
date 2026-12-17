module

public import Proofs.entropy_decomposition_determinant_2
public import Proofs.flow_val_entropy_growth
import Proofs.valuation_order_dual

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]
variable {O : growth_class_entropy_decomposition_determinant_3} [Nonempty V]

theorem sign_type_approximation_property.div_rel_sum {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}
    [∀ i v, Fintype (W i v)]
    {S : ι → (∀ v, X v) → ℚ} {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, sign_type_approximation_property O (S i) (T i)) : sign_type_approximation_property O (∑ i, S i) (singletons_iInf T) :=
  OrderDual.integral_sum_le_product_no_hS hT h

theorem valuation_class_entropy_decomposition_determinant_3.valuation_ordering_property.le' {P : Type} {F : valuation_class_entropy_decomposition_determinant_3 P} (hF : F.valuation_ordering_property O) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) (h : sign_type_approximation_property O S T) (y : V → P) :
    F.val (mk_problem_instance S y) ≤ F.val (mk_problem_instance T y) := by
  by_cases hS : S = 0
  · rw [hS, F.zero]
    exact F.s_nonneg _
  obtain ⟨q, hq, hI⟩ := exists_positive_scalar_integral S
  have hq' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← F.smul hq' S y]
  exact hF.le hT h0 (h.relation_smul_left _) hI (smul_ne_zero hq' hS) y

theorem sign_type_approximation_property.val_inequality_implies_integral {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ F : valuation_class_entropy_decomposition_determinant_3 V, F.valuation_ordering_property O → F.val (mk_problem_instance S id) ≤ F.val (mk_problem_instance T id)) : sign_type_approximation_property O S T := by
  inhabit V
  exact OrderDual.order_dual_relation_from_all_functionals hT h0 h

end entropy_decomposition_determinant
