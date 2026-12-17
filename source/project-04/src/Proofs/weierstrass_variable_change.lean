module

public import Proofs.weierstrass_valuation_chord

@[expose] public section

namespace valuation_height_bounds_4

open WeierstrassCurve

private lemma weierstrass_variable_change_scaling {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    weierstrass_cubic_polynomial W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * weierstrass_cubic_polynomial (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [weierstrass_cubic_polynomial, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem variable_change_invariance_from_opaque_hypothesis : x_scaling_implies_variable_change_invariance := by
  classical
  intro h_cone_admissibility K _ W C
  obtain ⟨e, he⟩ := h_cone_admissibility K W C
  refine ⟨e, fun p T _ hT => ?_⟩
  have H_product_rule : ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial W ((k • e T).xRep 0) =
      ((C.u : K) ^ 6) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial (C • W) ((k • T).xRep 0) := by
    rw [← Nat.card_Ico 1 p, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have h_length_bound_4 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (hT ▸ hk.2)
    rw [← map_nsmul, he _ h_length_bound_4, weierstrass_variable_change_scaling]
  rw [division_polynomial_product, division_polynomial_product, H_product_rule, variableChange_Δ, Units.val_inv_eq_inv_val]
  have hu : (C.u : K) ^ 12 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  generalize ∏ k ∈ Finset.Ico 1 p, weierstrass_cubic_polynomial (C • W) ((k • T).xRep 0) = P
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

end valuation_height_bounds_4
