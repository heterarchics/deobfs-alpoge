module
public import Proofs.dual_derivations_transcendence_2

@[expose] public section

namespace bounded_height_framework_2.V.derivation_logarithmic_matrix

variable {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {L : Type} [Field L] [CharZero L] [Algebra K L]

noncomputable def kernel_intermediate_field_derivation_logarithmic_matrix (d : Derivation ℚ K L) (hκ : ∀ x ∈ κ, d x = 0) : IntermediateField κ K where
  carrier := {y | d y = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := hκ c c.2
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem derivation_aeval_formula_derivation_logarithmic_matrix (d : Derivation ℚ K L) (C : IntermediateField κ K) (hC : ∀ c ∈ C, d c = 0)
    (x : K) (p : Polynomial C) :
    d (Polynomial.aeval x p) = Polynomial.aeval x (Polynomial.derivative p) • d x := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, add_smul]
  | monomial n a =>
    have ha : d (algebraMap C K a) = 0 := hC _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, ha, smul_zero, add_zero, map_mul, map_natCast, mul_smul, mul_smul,
      Nat.cast_smul_eq_nsmul K]

theorem derivation_uniqueness_from_basis_derivation_logarithmic_matrix_2 : derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 := by
  intro K _ _ κ L _ _ _ ι T hT d hκ h_poly_ideal
  let C := kernel_intermediate_field_derivation_logarithmic_matrix d hκ
  have hC : ∀ c ∈ C, d c = 0 := fun _ hc => hc
  have hle : Algebra.adjoin κ (Set.range T) ≤ C.toSubalgebra := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact h_poly_ideal i
  refine Derivation.ext fun x => ?_
  rw [Derivation.zero_apply]
  have halg : IsAlgebraic (Algebra.adjoin κ (Set.range T)) x := hT.isAlgebraic.isAlgebraic x
  have adjoin_is_algebraic : IsAlgebraic C x := IsAlgebraic.tower_top_of_subalgebra_le hle halg
  have : CharZero C := (algebraMap C K).charZero
  have hsep : (minpoly C x).Separable := (minpoly.irreducible adjoin_is_algebraic.isIntegral).separable
  have h0 := derivation_aeval_formula_derivation_logarithmic_matrix d C hC x (minpoly C x)
  rw [minpoly.aeval, map_zero] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval C x))

end bounded_height_framework_2.V.derivation_logarithmic_matrix
