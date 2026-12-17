import Proofs.witt_vector_cross_product

noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality
open MvPolynomial
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

namespace flat_witt_polynomial_identities

variable (p : ℕ) [hp : Fact p.Prime]

def witt_add_two_var_poly_flat_witt_polynomial_identities : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then X v.1 else 0) (WittVector.wittAdd p 1)

omit hp in
theorem witt_poly_bind1_identity {σ : Type} (f : ℕ → MvPolynomial σ ℤ) :
    bind₁ f (wittPolynomial p ℤ 1) = C (p : ℤ) * f 1 + f 0 ^ p := by
  simp [wittPolynomial_one]

theorem C_p_ne_zero {σ : Type} : (C (p : ℤ) : MvPolynomial σ ℤ) ≠ 0 := by
  simpa using hp.out.ne_zero

theorem C_p_times_witt_add_expansion : C (p : ℤ) * WittVector.wittAdd p 1 =
    C (p : ℤ) * (X (0, 1) + X (1, 1)) + X (0, 0) ^ p + X (1, 0) ^ p - (X (0, 0) + X (1, 0)) ^ p := by
  have h := _root_.wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [witt_poly_bind1_identity] at h
  simp only [map_add, bind₁_X_right, wittPolynomial_one, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero p
  rw [h0] at h
  rw [WittVector.wittAdd]
  linear_combination h

theorem C_p_times_witt_add_two_var : C (p : ℤ) * witt_add_two_var_poly_flat_witt_polynomial_identities p = X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (C_p_times_witt_add_expansion p)
  simpa [witt_add_two_var_poly_flat_witt_polynomial_identities] using h

theorem witt_add_coeff_one_flat_witt_polynomial_identities : WittVector.wittAdd p 1 = X (0, 1) + X (1, 1) + rename (fun i => (i, 0)) (witt_add_two_var_poly_flat_witt_polynomial_identities p) := by
  apply mul_left_cancel₀ (C_p_ne_zero p)
  have h := congrArg (rename fun i : Fin 2 => (i, 0)) (C_p_times_witt_add_two_var p)
  simp only [map_mul, map_sub, map_add, map_pow, rename_C, rename_X] at h
  linear_combination C_p_times_witt_add_expansion p - h

theorem witt_mul_coeff_one : WittVector.wittMul p 1 =
    C (p : ℤ) * X (0, 1) * X (1, 1) + X (0, 1) * X (1, 0) ^ p + X (1, 1) * X (0, 0) ^ p := by
  apply mul_left_cancel₀ (C_p_ne_zero p)
  have h := _root_.wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  rw [witt_poly_bind1_identity] at h
  simp only [map_mul, bind₁_X_right, wittPolynomial_one, map_add, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero p
  rw [h0] at h
  rw [WittVector.wittMul]
  linear_combination h

theorem witt_neg_coeff_one (hp2 : p ≠ 2) : WittVector.wittNeg p 1 = -X (0, 1) := by
  apply mul_left_cancel₀ (C_p_ne_zero p)
  have h := _root_.wittStructureInt_prop p (-X 0 : MvPolynomial (Fin 1) ℤ) 1
  rw [witt_poly_bind1_identity] at h
  simp only [map_neg, bind₁_X_right, wittPolynomial_one, map_add, map_mul, map_pow, rename_C, rename_X] at h
  have h0 : wittStructureInt p (-X 0 : MvPolynomial (Fin 1) ℤ) 0 = -X (0, 0) :=
    WittVector.wittNeg_zero p
  rw [h0, (hp.out.odd_of_ne_two hp2).neg_pow] at h
  rw [WittVector.wittNeg]
  linear_combination h

variable {p}

theorem witt_vector_add_coeff_one_ball_containment_transcendence_3 {S : Type} [CommRing S] (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (witt_add_two_var_poly_flat_witt_polynomial_identities p) := by
  rw [WittVector.add_coeff, witt_add_coeff_one_flat_witt_polynomial_identities]
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename]
  have frame_derivative_formula : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, 0)) = ![x.coeff 0, y.coeff 0] := by
    funext i
    fin_cases i <;> rfl
  rw [frame_derivative_formula]
  rfl

theorem witt_mul_coeff_one_general {S : Type} [CommRing S] (x y : WittVector p S) :
    (x * y).coeff 1 = p * x.coeff 1 * y.coeff 1 + x.coeff 1 * y.coeff 0 ^ p + y.coeff 1 * x.coeff 0 ^ p := by
  rw [WittVector.mul_coeff, witt_mul_coeff_one]
  simp [WittVector.peval]

theorem witt_neg_coeff_one_general (hp2 : p ≠ 2) {S : Type} [CommRing S] (x : WittVector p S) : (-x).coeff 1 = -x.coeff 1 := by
  rw [WittVector.neg_coeff, witt_neg_coeff_one p hp2]
  simp [WittVector.peval]

theorem aeval_eq_aeval_flat_witt_polynomial_identities {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (a b : S) :
    aeval ![a, b] (fermat_quotient_sum p) = aeval ![a, b] (witt_add_two_var_poly_flat_witt_polynomial_identities p) := by
  have h := WittVector.map_coeff (p := p) (aeval ![a, b] : MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] S).toRingHom
    (WittVector.teichmuller p (X 0) + WittVector.teichmuller p (X 1)) 1
  rw [map_add, WittVector.map_teichmuller, WittVector.map_teichmuller, witt_vector_add_coeff_one_ball_containment_transcendence_3] at h
  simp [WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos, fermat_quotient_sum] at h ⊢
  exact h.symm

theorem eq_map_flat_witt_polynomial_identities : fermat_quotient_sum p = map (algebraMap ℤ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (witt_add_two_var_poly_flat_witt_polynomial_identities p) := by
  have h := aeval_eq_aeval_flat_witt_polynomial_identities (p := p) (S := MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (X 0) (X 1)
  have hX : (![X 0, X 1] : Fin 2 → MvPolynomial (Fin 2) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) = X := by
    funext i
    fin_cases i <;> rfl
  rw [hX, aeval_X_left_apply, ← aeval_map_algebraMap (A := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), aeval_X_left_apply] at h
  exact h

variable (p) in
theorem is_homogeneous_flat_witt_polynomial_identities : (witt_add_two_var_poly_flat_witt_polynomial_identities p).IsHomogeneous p := by
  have hx : ∀ i : Fin 2, (X i ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p := fun i => by
    simpa using (isHomogeneous_X ℤ i).pow p
  have h1 : (X 0 + X 1 : MvPolynomial (Fin 2) ℤ).IsHomogeneous 1 := (isHomogeneous_X ℤ 0).add (isHomogeneous_X ℤ 1)
  have h2 := h1.pow p
  rw [one_mul] at h2
  have hR : (X 0 ^ p + X 1 ^ p - (X 0 + X 1) ^ p : MvPolynomial (Fin 2) ℤ).IsHomogeneous p :=
    ((hx 0).add (hx 1)).sub h2
  rw [← C_p_times_witt_add_two_var] at hR
  intro d hd
  apply hR
  rw [coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

end flat_witt_polynomial_identities

theorem witt_vector_polynomials_instance : flat_witt_polynomial_identities := by
  intro p hp hp2
  refine ⟨?_, fun S _ _ x y => ⟨?_, ?_, flat_witt_polynomial_identities.witt_neg_coeff_one_general hp2 x⟩⟩
  · rw [flat_witt_polynomial_identities.eq_map_flat_witt_polynomial_identities]
    exact (flat_witt_polynomial_identities.is_homogeneous_flat_witt_polynomial_identities p).map _
  · rw [flat_witt_polynomial_identities.witt_vector_add_coeff_one_ball_containment_transcendence_3, flat_witt_polynomial_identities.aeval_eq_aeval_flat_witt_polynomial_identities]
  · have hS : ((p : ℕ) : S) = 0 := by
      rw [← map_natCast (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S), ← map_natCast (algebraMap (ZMod p) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), ZMod.natCast_self,
        map_zero, map_zero]
    rw [flat_witt_polynomial_identities.witt_mul_coeff_one_general, hS]
    ring

end bounded_height_framework.Flat.paired_orthogonality
