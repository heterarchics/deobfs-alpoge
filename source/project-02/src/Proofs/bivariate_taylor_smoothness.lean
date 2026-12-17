import Mathlib

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.alg_hom_smoothness.two_var_taylor_smoothness

open MvPolynomial

variable {L A : Type} [Field L] [CommRing A] [Algebra L A]

private theorem mv_poly_two_var_taylor_decomposition (P : MvPolynomial (Fin 2) L) (p : Fin 2 → L) :
    ∃ G H : MvPolynomial (Fin 2) L, P = C (eval p P) + (X 0 - C (p 0)) * G + (X 1 - C (p 1)) * H := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, 0, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨G₁, H₁, h₁⟩ := hP
    obtain ⟨G₂, H₂, h₂⟩ := hQ
    refine ⟨G₁ + G₂, H₁ + H₂, ?_⟩
    simp only [map_add]
    linear_combination h₁ + h₂
  | mul_X P i hP =>
    obtain ⟨G, H, h⟩ := hP
    fin_cases i
    · refine ⟨G * X 0 + C (eval p P), H * X 0, ?_⟩
      simp only [Fin.zero_eta, map_mul, eval_X]
      linear_combination (X 0 : MvPolynomial (Fin 2) L) * h
    · refine ⟨G * X 1, H * X 1 + C (eval p P), ?_⟩
      simp only [Fin.mk_one, map_mul, eval_X]
      linear_combination (X 1 : MvPolynomial (Fin 2) L) * h

private theorem frame_eval_polynomial (y z : A) (χ : A →ₐ[L] L) (P : MvPolynomial (Fin 2) L) :
    χ (aeval ![y, z] P) = eval ![χ y, χ z] P := by
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun i => χ (![y, z] i)) = ![χ y, χ z] := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  rfl

theorem smooth_point_criterion_via_partial_derivative (y z : A) (F : MvPolynomial (Fin 2) L)
    (existence_of_differentiable_determinant_function : ∀ G : MvPolynomial (Fin 2) L, aeval ![y, z] G = 0 → F ∣ G) (hF : aeval ![y, z] F = 0)
    (χ : A →ₐ[L] L) :
    eval ![χ y, χ z] (pderiv 1 F) ≠ 0 ↔ ∃ s ∈ (aeval (R := L) ![y, z]).range, χ s ≠ 0 ∧
      ∃ u ∈ (aeval (R := L) ![y, z]).range, s * (z - algebraMap L A (χ z)) = (y - algebraMap L A (χ y)) * u := by
  have h_point_map_additive : eval ![χ y, χ z] F = 0 := by rw [← frame_eval_polynomial, hF, map_zero]
  constructor
  · intro hd
    obtain ⟨G, H, hGH⟩ := mv_poly_two_var_taylor_decomposition F ![χ y, χ z]
    have homogeneous_poly_deriv_at_zero : eval ![χ y, χ z] (pderiv 1 F) = eval ![χ y, χ z] H := by
      rw [hGH]
      simp [Derivation.leibniz, pderiv_X]
    have h0 := congrArg (aeval (R := L) ![y, z]) hGH
    simp only [hF, h_point_map_additive, map_add, map_mul, map_sub, aeval_X, aeval_C, map_zero, zero_add,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    refine ⟨aeval ![y, z] H, ⟨H, rfl⟩, ?_, -aeval ![y, z] G, ⟨-G, map_neg _ _⟩, ?_⟩
    · rw [frame_eval_polynomial, ← homogeneous_poly_deriv_at_zero]
      exact hd
    · linear_combination -h0
  · rintro ⟨s, h_rs_bound, hs, u, h_u_in_r, transcendence_basis_implies_intermediate_field_generation⟩ hd
    obtain ⟨S, hS⟩ := h_rs_bound
    obtain ⟨U, hU⟩ := h_u_in_r
    replace hS : aeval ![y, z] S = s := hS
    replace hU : aeval ![y, z] U = u := hU
    subst hS hU
    have hG : aeval ![y, z] (S * (X 1 - C (χ z)) - (X 0 - C (χ y)) * U) = 0 := by
      simp only [map_sub, map_mul, aeval_X, aeval_C, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination transcendence_basis_implies_intermediate_field_generation
    obtain ⟨Q, hQ⟩ := existence_of_differentiable_determinant_function _ hG
    have h1 := congrArg (fun P => eval ![χ y, χ z] (pderiv 1 P)) hQ
    simp only [Derivation.leibniz, map_sub, map_mul, map_add, smul_eq_mul, pderiv_X, pderiv_C,
      eval_X, eval_C, h_point_map_additive, hd] at h1
    rw [frame_eval_polynomial] at hs
    apply hs
    simpa using h1

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle.smooth_approximation_tools_2.alg_hom_smoothness.two_var_taylor_smoothness
