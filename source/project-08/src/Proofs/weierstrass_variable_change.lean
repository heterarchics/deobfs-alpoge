module
public import Proofs.weierstrass_torsion_valuation

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private lemma b2_b4_variable_change_identity {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    6 * ((C.u : K) ^ 2 * x + C.r) ^ 2 + W.b₂ * ((C.u : K) ^ 2 * x + C.r) + W.b₄ =
      (C.u : K) ^ 4 * (6 * x ^ 2 + (C • W).b₂ * x + (C • W).b₄) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rw [variableChange_b₂, variableChange_b₄, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma polynomial_variable_change {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    weierstrass_cubic_polynomial W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * weierstrass_cubic_polynomial (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [weierstrass_cubic_polynomial]
  rw [variableChange_b₂, variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem main_result_invariance_under_variable_change : invariant_under_variable_change_valuation_height_bounds_5_2 := by
  classical
  intro K _ W C ε p T _ hε _ hT
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hx : ∀ k ∈ Finset.Ico 1 p,
      (k • ε T).xRep 0 = (C.u : K) ^ 2 * (k • T).xRep 0 + C.r := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [← map_nsmul]
    refine hε _ fun h0 => ?_
    have := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
    omega
  have hsum : ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • ε T).xRep 0 ^ 2 + W.b₂ * (k • ε T).xRep 0 + W.b₄) =
      (C.u : K) ^ 4 * ∑ k ∈ Finset.Ico 1 p,
        (6 * (k • T).xRep 0 ^ 2 + (C • W).b₂ * (k • T).xRep 0 + (C • W).b₄) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [hx k hk, b2_b4_variable_change_identity]
  have H_product_rule : ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • ε T).xRep 0) =
      (C.u : K) ^ (6 * (p - 1)) * ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial (C • W) ((k • T).xRep 0) := by
    rw [Finset.prod_congr rfl fun k hk => by rw [hx k hk, polynomial_variable_change],
      Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, pow_mul]
  simp only [modified_c4_invariant, division_polynomial_product]
  rw [hsum, H_product_rule, variableChange_c₄, variableChange_Δ, Units.val_inv_eq_inv_val]
  generalize ∑ k ∈ Finset.Ico 1 p,
    (6 * (k • T).xRep 0 ^ 2 + (C • W).b₂ * (k • T).xRep 0 + (C • W).b₄) = S
  generalize ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial (C • W) ((k • T).xRep 0) = P
  have key : ((C.u : K)⁻¹ ^ 12) ^ (p - 1) = ((C.u : K) ^ (6 * (p - 1)))⁻¹ ^ 2 := by
    rw [← pow_mul, ← inv_pow, ← pow_mul]
    ring_nf
  have hm : (C.u : K) ^ (6 * (p - 1)) ≠ 0 := pow_ne_zero _ hu
  rw [mul_pow, key]
  generalize (C.u : K) ^ (6 * (p - 1)) = m at hm ⊢
  field_simp

end valuation_height_bounds_4
