import Proofs.principal_divisor_class

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem valuation_of_element_formula (morphism_evaluation_at_points : valuation_finite_support) {y : F} (hy : y ≠ 0) (P : valuation_subring_data_reduced_basis_valuation k F) :
    neg_val_definition k y P = max 0 (-(P.to_fin_conversion y)) := by
  unfold neg_val_definition
  refine divisor_data.finite_support_sum_eval _ ((morphism_evaluation_at_points k F y hy).subset fun Q hQ => ?_) P
  simp only [Function.mem_support, Set.mem_ofPred_eq] at hQ ⊢
  intro h
  apply hQ
  rw [h]
  simp

omit [alg_closed_char_zero_with_transcendental_ext k F] in
private theorem transcendental_implies_powers_linear_independent {x : F} (hx : Transcendental k x) :
    LinearIndependent k fun j : ℕ => x ^ j := by
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx))
  simpa [Polynomial.coe_basisMonomials, Function.comp_def] using h

theorem eleven_hypotheses_imply_opaque_existence : eleven_hypotheses_imply_weak_approximation := by
  intro hN hI hF hS hM _ _ _ morphism_evaluation_at_points _ k F _ _ _ _ x hx
  obtain ⟨pred_trace, hfin⟩ := hN k F x hx
  have := hfin
  have hx0 : x ≠ 0 := by simpa using hx 0
  let u := Module.finBasis (IntermediateField.adjoin k {x}) F
  have hu0 : ∀ i, (u i : F) ≠ 0 := fun i => u.ne_zero i
  let C : divisor_data k F := ∑ i, neg_val_definition k (u i : F)
  have h_intro_13 : ∀ (P : valuation_subring_data_reduced_basis_valuation k F) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      max 0 (-(P.to_fin_conversion (u i))) ≤ C P := by
    intro P i
    rw [← valuation_of_element_formula morphism_evaluation_at_points (hu0 i) P]
    simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.single_le_sum (f := fun i => neg_val_definition k (u i : F) P) (fun i' _ => ?_)
      (Finset.mem_univ i)
    rw [valuation_of_element_formula morphism_evaluation_at_points (hu0 i') P]
    exact le_max_left _ _
  have valuation_compat_4 : 0 ≤ C := by
    intro P
    by_cases hn : Module.finrank (IntermediateField.adjoin k {x}) F = 0
    · simp only [C, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply]
      exact Finset.sum_nonneg fun i _ => by
        rw [valuation_of_element_formula morphism_evaluation_at_points (hu0 i) P]
        exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (h_intro_13 P ⟨0, Nat.pos_of_ne_zero hn⟩)
  refine ⟨C.degree_2, fun r => ?_⟩
  set A := (r : ℤ) • neg_val_definition k x with hA
  have hmem : ∀ (j : Fin (r + 1)) (i : Fin (Module.finrank (IntermediateField.adjoin k {x}) F)),
      x ^ (j : ℕ) * u i ∈ bounded_element_submodule k (A + C) := by
    intro j i
    rw [hI k F]
    intro P
    right
    have hj : (j : ℤ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp j.2
    rw [hM k F P _ _ (pow_ne_zero _ hx0) (hu0 i), P.valuation_nat_pow_scales hM hx0]
    simp only [hA, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [valuation_of_element_formula morphism_evaluation_at_points hx0 P]
    have hc := h_intro_13 P i
    have hui := le_max_right 0 (-(P.to_fin_conversion (u i)))
    rcases le_total 0 (P.to_fin_conversion x) with h | h
    · rw [max_eq_left (by omega)]
      nlinarith
    · rw [max_eq_right (by omega)]
      nlinarith
  let V := bounded_element_submodule k (A + C)
  let v : Fin (r + 1) × Fin (Module.finrank (IntermediateField.adjoin k {x}) F) → V :=
    fun p => ⟨x ^ (p.1 : ℕ) * u p.2, hmem p.1 p.2⟩
  have house_pow_le_pow_house : LinearIndependent k fun j : Fin (r + 1) =>
      (IntermediateField.AdjoinSimple.gen k x) ^ (j : ℕ) := by
    refine LinearIndependent.of_comp (IsScalarTower.toAlgHom k (IntermediateField.adjoin k {x}) F).toLinearMap ?_
    have h := (transcendental_implies_powers_linear_independent pred_trace).comp (fun j : Fin (r + 1) => (j : ℕ))
      Fin.val_injective
    convert h using 1
    funext j
    simp
  have H_product_rule := linearIndependent_smul house_pow_le_pow_house u.linearIndependent
  have frame_derivative_formula : LinearIndependent k v := by
    refine LinearIndependent.of_comp V.subtype ?_
    convert H_product_rule using 1
    funext p
    simp [v, Algebra.smul_def]
  have : FiniteDimensional k V := hF k F _
  have hcard := frame_derivative_formula.fintype_card_le_finrank
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  have reduce_polynomial_identity_to_S := hS k F A (A + C) (le_add_of_nonneg_right valuation_compat_4)
  rw [add_sub_cancel_left] at reduce_polynomial_identity_to_S
  have h_antidiag_card_bound : ((r + 1 : ℕ) : ℤ) * Module.finrank (IntermediateField.adjoin k {x}) F ≤
      Module.finrank k V := by exact_mod_cast hcard
  push_cast at h_antidiag_card_bound
  have hn : (0 : ℤ) ≤ Module.finrank (IntermediateField.adjoin k {x}) F := by positivity
  linarith

end bounded_height_framework.reduced_basis_valuation
