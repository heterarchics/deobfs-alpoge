module
public import Proofs.valuation_extension_complex
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main bounded_height_framework_2.gaussian_theta_transformations.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.schmidt_subspace_valuation

variable [Algebra dual_algebraic_closure_Q ℂ]

omit [Algebra dual_algebraic_closure_Q ℂ] in
theorem number_field_countable_algebraic_dependence_and_number_fields (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] : Countable K :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

omit [Algebra dual_algebraic_closure_Q ℂ] in
theorem subfield_closure_countable_algebraic_dependence_and_number_fields {S : Set ℂ} (hS : S.Countable) : Countable (Subfield.closure S) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max S).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0_iff.2 hS.to_subtype

theorem alg_indep_affine_transform {J : Type} {t : J → ℂ} (ht : AlgebraicIndependent dual_algebraic_closure_Q t)
    (a : J → dual_algebraic_closure_Q) {b : dual_algebraic_closure_Q} (hb : b ≠ 0) :
    AlgebraicIndependent dual_algebraic_closure_Q fun j => algebraMap dual_algebraic_closure_Q ℂ (a j) + algebraMap dual_algebraic_closure_Q ℂ b * t j := by
  set f : J → MvPolynomial J dual_algebraic_closure_Q := fun j =>
    MvPolynomial.C (a j) + MvPolynomial.C b * MvPolynomial.X j
  set g : J → MvPolynomial J dual_algebraic_closure_Q := fun j =>
    MvPolynomial.C (-(a j / b)) + MvPolynomial.C b⁻¹ * MvPolynomial.X j
  have hgf : ∀ p, MvPolynomial.bind₁ g (MvPolynomial.bind₁ f p) = p := by
    intro p
    have hX : (fun j => MvPolynomial.bind₁ g (f j)) = MvPolynomial.X := by
      funext j
      simp only [f, g, map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      rw [mul_add, ← add_assoc, ← MvPolynomial.C_mul, ← map_add, ← mul_assoc, ← MvPolynomial.C_mul,
        mul_inv_cancel₀ hb, map_one, one_mul]
      field_simp
      simp
    rw [MvPolynomial.bind₁_bind₁, hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [algebraicIndependent_iff]
  intro p hp
  have h0 : MvPolynomial.aeval t (MvPolynomial.bind₁ f p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    convert hp using 2
    ext j
    simp [f]
  rw [← hgf p, ht.eq_zero_of_aeval_eq_zero _ h0, map_zero]

theorem derivation_on_algebraically_independent (hD : auxiliary_system_monotonicity) {J : Type} {T : J → ℂ}
    (hT : AlgebraicIndependent dual_algebraic_closure_Q T) (c : J → ℂ) :
    ∃ D : Derivation dual_algebraic_closure_Q ℂ ℂ, ∀ j, D (T j) = c j := by
  obtain ⟨D, -, hdc_2⟩ := (hD J T).1 ⊥ c (hT.extendScalars _)
  exact ⟨D, hdc_2⟩

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main.schmidt_subspace_valuation
