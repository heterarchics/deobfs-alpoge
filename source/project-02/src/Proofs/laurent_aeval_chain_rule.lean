import Proofs.laurent_series_derivative_5

noncomputable section

open scoped LaurentSeries
open MvPolynomial Matrix

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hensel_laurent_derivatives.linear_map_laurent_valuation
open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

variable {R : Type} [CommRing R]

theorem cross_product_adjugate_identity (M : Matrix (Fin 3) (Fin 3) R) (u v : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ (M *ᵥ v) = M.adjugateᵀ *ᵥ (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

theorem pderiv_aeval_chain_rule_schmidt_bunnell_jacobian {σ τ : Type} [Fintype σ] (P : MvPolynomial σ R) (v : σ → MvPolynomial τ R)
    (i : τ) : pderiv i (aeval v P) = ∑ j, pderiv i (v j) * aeval v (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_add, mul_add]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply]
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem hahn_algebra_map_single_zero (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.single 0 r := by
  simp [HahnSeries.algebraMap_apply']

private theorem coeff_int_mul_smul (r : R) (y : R⸨X⸩) (n : ℤ) :
    (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := by
  rw [hahn_algebra_map_single_zero, HahnSeries.coeff_single_zero_mul]

private theorem derivative_algebra_map_mul (r : R) (y : R⸨X⸩) :
    LaurentSeries.derivative R (algebraMap R R⸨X⸩ r * y) =
      algebraMap R R⸨X⸩ r * LaurentSeries.derivative R y := by
  rw [hahn_algebra_map_single_zero, HahnSeries.single_zero_mul_eq_smul, HahnSeries.single_zero_mul_eq_smul,
    LinearMap.map_smul]

private theorem matrix_vec_mul_coeff_zero (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) (n : ℤ) :
    ((M.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff n = (M *ᵥ fun j => (X j).coeff n) i := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, HahnSeries.coeff_add,
    coeff_int_mul_smul]

private theorem aeval_linear_map_identity {A : Type} [CommRing A] [Algebra R A] (M : Matrix (Fin 3) (Fin 3) R)
    (X : Fin 3 → A) (k : Fin 3) :
    aeval X ((M.map C *ᵥ MvPolynomial.X) k) = (M.map (algebraMap R A) *ᵥ X) k := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

private theorem aeval_composed_linear_map {A : Type} [CommRing A] [Algebra R A]
    (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → A) (P : quotient_etale_pderiv_vanishing R) :
    aeval X (aeval (M.map C *ᵥ MvPolynomial.X) P) = aeval (M.map (algebraMap R A) *ᵥ X) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  exact congrArg (fun v => aeval v P) (funext fun k => aeval_linear_map_identity M X k)

private theorem pderiv_linear_form (M : Matrix (Fin 3) (Fin 3) R) (j k : Fin 3) :
    pderiv k ((M.map C *ᵥ (MvPolynomial.X : Fin 3 → quotient_etale_pderiv_vanishing R)) j) = C (M j k) := by
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three, pderiv_X]

private theorem linear_form_is_homogeneous_one_linear_map_laurent_valuation (N : Matrix (Fin 3) (Fin 3) R) (k : Fin 3) :
    ((N.map C *ᵥ (MvPolynomial.X : Fin 3 → quotient_etale_pderiv_vanishing R)) k).IsHomogeneous 1 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three]
  exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

private theorem invertible_matrix_preserves_valuation {M N : Matrix (Fin 3) (Fin 3) R} (hNM : N * M = 1)
    {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (hy : is_integral_over_adjoin X y) :
    is_integral_over_adjoin (M.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  obtain ⟨n, H, hH, h⟩ := hy (Mᵀ *ᵥ l) (by
    rw [← hl]
    simp only [matrix_vec_mul_coeff_zero]
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_three]
    ring)
  refine ⟨n, aeval (N.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have h1 := hH.aeval _ (linear_form_is_homogeneous_one_linear_map_laurent_valuation N)
    rwa [one_mul] at h1
  · rw [aeval_composed_linear_map, mulVec_mulVec, ← Matrix.map_mul, hNM,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, ← h]
    congr 2
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
      ← HahnSeries.single_zero_mul_eq_smul, hahn_algebra_map_single_zero, ← HahnSeries.C_apply, map_add,
      map_mul]
    ring

private theorem subalgebra_invariant_under_GL (M : GL (Fin 3) R) (X : Fin 3 → R⸨X⸩) :
    special_subalgebra (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = special_subalgebra X := by
  unfold special_subalgebra
  congr 1
  ext y
  constructor
  · intro hy
    have := invertible_matrix_preserves_valuation (M := (M⁻¹ : GL (Fin 3) R).1) (N := M.1) (Units.mul_inv M) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec] at this
  · exact invertible_matrix_preserves_valuation (Units.inv_mul M)

theorem gl_conjugation_preserves_valuation_and_relation (G G' : quotient_etale_pderiv_vanishing R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩)
    (ρ : R⸨X⸩) (hb : hensel_lift_data G x X ρ) (M : GL (Fin 3) R) (c : Rˣ)
    (hG : G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G') :
    special_subalgebra (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = special_subalgebra X ∧
      ∃ ρ', hensel_lift_data G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ' := by
  refine ⟨subalgebra_invariant_under_GL M X, ?_⟩
  obtain ⟨h0, hc, rho_pow_pos, h_is_unit_11, h_shift_degree_eq⟩ := hb
  have h_nat_degree_lt : aeval X G = algebraMap R R⸨X⸩ c * aeval (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) G' := by
    rw [hG, map_mul, aeval_C, aeval_composed_linear_map]
  have log_height_eq_2 : braid_vector G X = algebraMap R R⸨X⸩ c •
      ((M.1.map (algebraMap R R⸨X⸩))ᵀ *ᵥ braid_vector G' (M.1.map (algebraMap R R⸨X⸩) *ᵥ X)) := by
    funext k
    simp only [braid_vector, Pi.smul_apply, smul_eq_mul]
    rw [hG, pderiv_C_mul, pderiv_aeval_chain_rule_schmidt_bunnell_jacobian]
    simp only [pderiv_linear_form, map_mul, aeval_C, map_sum, aeval_composed_linear_map]
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply]
    rfl
  have homogeneous_poly_deriv_at_zero : (fun i => LaurentSeries.derivative R ((M.1.map (algebraMap R R⸨X⸩) *ᵥ X) i)) =
      M.1.map (algebraMap R R⸨X⸩) *ᵥ fun i => LaurentSeries.derivative R (X i) := by
    funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, derivative_algebra_map_mul]
  have det_bound_divisibility : IsUnit M.1.det := isUnit_det_of_left_inverse (Units.inv_mul M)
  refine ⟨algebraMap R R⸨X⸩ ((c : R) * M.1.det) * ρ, ?_, fun i => ?_, fun n hn => ?_, ?_, ?_⟩
  · have h1 := congrArg (algebraMap R R⸨X⸩ (↑c⁻¹ : R) * ·) (h_nat_degree_lt.symm.trans h0)
    simpa [← mul_assoc, ← map_mul] using h1
  · refine ⟨?_, fun n hn => ?_⟩
    · rw [matrix_vec_mul_coeff_zero]
      congr 1
      funext j
      exact (hc j).1
    · rw [matrix_vec_mul_coeff_zero]
      have h2 : (fun j => (X j).coeff n) = 0 := funext fun j => (hc j).2 n hn
      rw [h2, mulVec_zero]
      rfl
  · rw [coeff_int_mul_smul, rho_pow_pos n hn, mul_zero]
  · rw [coeff_int_mul_smul]
    exact (c.isUnit.mul det_bound_divisibility).mul h_is_unit_11
  · rw [homogeneous_poly_deriv_at_zero, cross_product_adjugate_identity, h_shift_degree_eq, log_height_eq_2, mulVec_smul, mulVec_smul, mulVec_mulVec, ← transpose_mul,
      mul_adjugate, transpose_smul, transpose_one, smul_mulVec, one_mulVec, smul_smul,
      smul_smul]
    congr 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_mul]
    ring

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.hensel_laurent_derivatives.linear_map_laurent_valuation
