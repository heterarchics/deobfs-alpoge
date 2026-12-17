module
public import Proofs.valuation_log_height

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4.valuation_log_height_conjectures

open Polynomial Module

private theorem x_squared_plus_one_irreducible : Irreducible (X ^ 2 + C 1 : ℚ[X]) := by
  refine irreducible_of_degree_le_three_of_not_isRoot (by simp) fun x hx => ?_
  have : x ^ 2 + 1 = 0 := by simpa using hx
  nlinarith [sq_nonneg x]

theorem exists_quadratic_field_with_conjugation_negating_sqrt_valuation_log_height_conjectures_3 : exists_quadratic_field_with_conjugation_negating_sqrt_valuation_log_height_conjectures_2 := by
  set f : ℚ[X] := X ^ 2 + C 1 with hf
  have : Fact (Irreducible f) := ⟨x_squared_plus_one_irreducible⟩
  let pb := AdjoinRoot.powerBasis x_squared_plus_one_irreducible.ne_zero
  have : FiniteDimensional ℚ (AdjoinRoot f) := pb.finite
  have : NumberField (AdjoinRoot f) := ⟨⟩
  have bounded_integral_power_and_root : AdjoinRoot.root f ^ 2 = -1 := by
    have := AdjoinRoot.eval₂_root f
    simp only [hf, map_one, eval₂_add, eval₂_X_pow, eval₂_one] at this
    exact eq_neg_of_add_eq_zero_left this
  let σ : AdjoinRoot f →+* AdjoinRoot f :=
    AdjoinRoot.lift (AdjoinRoot.of f) (-AdjoinRoot.root f) (by simp [hf, bounded_integral_power_and_root])
  have hσ : σ (AdjoinRoot.root f) = -AdjoinRoot.root f := AdjoinRoot.lift_root _
  have h_involution : σ.comp σ = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro a
      change σ (σ (AdjoinRoot.mk f (C a))) = AdjoinRoot.mk f (C a)
      simp only [AdjoinRoot.mk_C, σ, AdjoinRoot.lift_of]
    · change σ (σ (AdjoinRoot.mk f X)) = AdjoinRoot.mk f X
      rw [AdjoinRoot.mk_X, hσ, map_neg, hσ, neg_neg]
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, ?_,
    (RingEquiv.ofRingHom σ σ h_involution h_involution).toRatAlgEquiv, AdjoinRoot.root f, bounded_integral_power_and_root, hσ⟩
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_add_C]

end valuation_height_bounds_4.valuation_log_height_conjectures
