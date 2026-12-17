module
public import Proofs.valuation_extension_complex

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open bounded_height_framework_2.gaussian_theta_transformations.Dual MvPolynomial

namespace ring_endomorphism_algebraic_image

variable [Algebra dual_algebraic_closure_Q ℂ]

theorem ring_endomorphism_preserves_algebraic_image (σ : ℂ ≃+* ℂ) (x : dual_algebraic_closure_Q) :
    ∃ c : dual_algebraic_closure_Q, algebraMap dual_algebraic_closure_Q ℂ c = σ (algebraMap dual_algebraic_closure_Q ℂ x) := by
  set z := σ (algebraMap dual_algebraic_closure_Q ℂ x)
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have hz : IsIntegral dual_algebraic_closure_Q z :=
    ((hx.map (IsScalarTower.toAlgHom ℚ dual_algebraic_closure_Q ℂ)).map σ.toRingHom.toRatAlgHom).tower_top
  have hq : (minpoly dual_algebraic_closure_Q z).leadingCoeff = 1 := minpoly.monic hz
  have h : (minpoly dual_algebraic_closure_Q z).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible dual_algebraic_closure_Q (minpoly.irreducible hz)
  have hr : Polynomial.aeval z (minpoly dual_algebraic_closure_Q z) = 0 := minpoly.aeval dual_algebraic_closure_Q z
  rw [Polynomial.eq_X_add_C_of_degree_eq_one h, hq, Polynomial.C_1, one_mul, Polynomial.aeval_add,
    Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_eq_neg] at hr
  exact ⟨-(minpoly dual_algebraic_closure_Q z).coeff 0, by rw [map_neg]; exact hr.symm⟩

end ring_endomorphism_algebraic_image

public theorem hermitian_form_structure_as_theorem : hermitian_form_structure_matrix_quadratic_forms_2 := by
  intro _ L m J I R _ _ _ θ θ' T τ hd hT hτ
  classical
  choose c hc using fun (r : R) (j : J) => ring_endomorphism_algebraic_image.ring_endomorphism_preserves_algebraic_image (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => ring_endomorphism_algebraic_image.ring_endomorphism_preserves_algebraic_image (τ r) (θ' j)
  have h_matrix_identity_2 : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap dual_algebraic_closure_Q ℂ).injective
    have hsum : algebraMap dual_algebraic_closure_Q ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap dual_algebraic_closure_Q ℂ (θ j)) * algebraMap dual_algebraic_closure_Q ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) dual_algebraic_closure_Q := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) dual_algebraic_closure_Q →ₐ[dual_algebraic_closure_Q] MvPolynomial (R × I) dual_algebraic_closure_Q :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id dual_algebraic_closure_Q _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, h_matrix_identity_2]
    simp
  have hY : AlgebraicIndependent dual_algebraic_closure_Q Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert map_commutes_homogeneous_component_linear_forms_and_integrality_conditions using 1
  ext a
  simp [Y, map_sum, hc]

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
