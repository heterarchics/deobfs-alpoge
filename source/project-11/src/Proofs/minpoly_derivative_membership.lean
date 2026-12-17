import Proofs.integral_valuation_trace

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin Pointwise
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

variable {x : F} (hx : transcendental_separable_char_p_frobenius_coefficients k x)
include hx

theorem derivative_minpoly_adjoin_membership {y : F} (hy : ∀ P : place_type_measure_minkowski_constructions k F, 0 ≤ P.to_fin_conversion x → 0 ≤ P.to_fin_conversion y)
    (hgen : IntermediateField.adjoin k {x, y} = ⊤) (f : F)
    (hf : ∀ P : place_type_measure_minkowski_constructions k F, 0 ≤ P.to_fin_conversion x → 0 ≤ P.to_fin_conversion f) :
    Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) * f ∈ Algebra.adjoin k {x, y} := by
  classical
  have : FiniteDimensional k⟮x⟯ F := transcendental_finite_dimensional_valuation_derivation_degree hx.1
  have : Algebra.IsSeparable k⟮x⟯ F := hx.2
  have : UniqueFactorizationMonoid (Algebra.adjoin k {x}) :=
    Transcendental.uniqueFactorizationMonoid_adjoin (h := hx.1)
  have is_integral_y : IsIntegral (Algebra.adjoin k {x}) y := (integral_element_iff_polynomial_nonneg hx y).mpr hy
  have h_good_sequence : IsIntegral (Algebra.adjoin k {x}) f := (integral_element_iff_polynomial_nonneg hx f).mpr hf
  have h_nf_bounds : IsIntegral k⟮x⟯ y := Algebra.IsIntegral.isIntegral y
  have subfield_membership : k⟮x⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen
  have htop : Algebra.adjoin k⟮x⟯ {y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_nf_bounds.isAlgebraic, subfield_membership]
    rfl
  have key := traceForm_dualSubmodule_adjoin (Algebra.adjoin k {x}) k⟮x⟯ htop is_integral_y
  have hmem : f ∈ (Algebra.traceForm k⟮x⟯ F).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin k {x}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro a ha
    have ha' : IsIntegral (Algebra.adjoin k {x}) a :=
      adjoin_le_integralClosure is_integral_y ha
    have ht := Algebra.isIntegral_trace (L := k⟮x⟯) (h_good_sequence.mul ha')
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    exact ⟨r, hr⟩
  rw [key, Submodule.mem_smul_pointwise_iff_exists] at hmem
  obtain ⟨s, hs, rfl⟩ := hmem
  have kernel_nonzero : Polynomial.aeval y (Polynomial.derivative (minpoly k⟮x⟯ y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable k⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _)
  rw [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ kernel_nonzero, one_mul, Set.insert_eq,
    Algebra.adjoin_union_eq_adjoin_adjoin]
  exact hs

end multivariate_polynomial_homogeneous.valuation_trace_derivations
