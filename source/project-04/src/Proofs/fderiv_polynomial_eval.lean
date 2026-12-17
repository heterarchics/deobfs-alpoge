import Proofs.scheme_ideal_approximation

noncomputable section

open MvPolynomial Filter Topology

namespace bounded_height_framework.main_multivariable_approximation.frame_polynomial_evaluation

open bounded_height_framework.main_multivariable_approximation

variable {n N : ℕ}

theorem mv_poly_has_fderiv (G : MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    HasFDerivAt (fun z : complex_vector_main_multivariable_approximation N => eval z G)
      (∑ i, eval y (pderiv i G) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := by
  induction G using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext z
      simp
    · simp [add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun z : complex_vector_main_multivariable_approximation N => z i)
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) i) y := hasFDerivAt_apply i y
    convert hp.mul hX using 1
    · ext z
      simp
    · ext v
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, mul_add,
        Finset.sum_add_distrib, Finset.mul_sum, mul_comm, mul_left_comm]

theorem fderiv_zero_on_vanishing_composition (G : MvPolynomial (Fin N) ℂ) {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N}
    {y : complex_vector_main_multivariable_approximation n} (hχ : DifferentiableAt ℂ χ y) (h0 : ∀ᶠ z in 𝓝 y, eval (χ z) G = 0)
    (v : complex_vector_main_multivariable_approximation n) :
    braid_vector G (χ y) ⬝ᵥ fderiv ℂ χ y v = 0 := by
  have hG := (mv_poly_has_fderiv G (χ y)).comp y hχ.hasFDerivAt
  have k_nonneg : HasFDerivAt (fun z => eval (χ z) G) (0 : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ) y :=
    (hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq h0
  have h1 := congrArg (fun L : complex_vector_main_multivariable_approximation n →L[ℂ] ℂ => L v) (hG.unique k_nonneg)
  simpa [braid_vector, dotProduct] using h1

theorem euler_homogeneous_polynomial {G : MvPolynomial (Fin N) ℂ} {e : ℕ} (hG : G.IsHomogeneous e)
    (y : complex_vector_main_multivariable_approximation N) :
    braid_vector G y ⬝ᵥ y = e * eval y G := by
  have h := congrArg (eval y) hG.sum_X_mul_pderiv
  simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
  simp only [braid_vector, dotProduct]
  rw [← h]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem quotient_diff_at_analytic_set (Z : implicit_function_data_main_multivariable_approximation n) (S : Polynomial (MvPolynomial (Fin n) ℂ))
    {U : Set (complex_vector_main_multivariable_approximation n)} {τ : complex_vector_main_multivariable_approximation n → ℂ} (hU : Z.local_section U τ) {y : complex_vector_main_multivariable_approximation n} (hy : y ∈ U) :
    DifferentiableAt ℂ (fun z => ring_hom_from_pq S (z, τ z) / eval z Z.discriminant_bound_polynomial_coefficient_height_bounds) y := by
  have hτ : DifferentiableAt ℂ τ y := hU.2.1.differentiableAt (hU.1.mem_nhds hy)
  have hd : eval y Z.discriminant_bound_polynomial_coefficient_height_bounds ≠ 0 := (hU.2.2 y hy).2
  have aeval_height_bound_height_valuation_bounds : ∀ P : MvPolynomial (Fin n) ℂ, DifferentiableAt ℂ (fun z : complex_vector_main_multivariable_approximation n => eval z P) y :=
    fun P => (mv_poly_has_fderiv P y).differentiableAt
  have hnum : DifferentiableAt ℂ (fun z => ring_hom_from_pq S (z, τ z)) y := by
    simp only [ring_hom_from_pq, Polynomial.eval₂_eq_sum_range]
    exact DifferentiableAt.fun_sum fun k _ => (aeval_height_bound_height_valuation_bounds _).mul (hτ.pow k)
  simp only [div_eq_mul_inv]
  exact hnum.fun_mul ((aeval_height_bound_height_valuation_bounds Z.discriminant_bound_polynomial_coefficient_height_bounds).fun_inv hd)

theorem fderiv_component_eq_component_fderiv {χ : complex_vector_main_multivariable_approximation n → complex_vector_main_multivariable_approximation N} {y : complex_vector_main_multivariable_approximation n}
    (h : ∀ i, DifferentiableAt ℂ (fun z => χ z i) y) (v : complex_vector_main_multivariable_approximation n) (i : Fin N) :
    fderiv ℂ χ y v i = fderiv ℂ (fun z => χ z i) y v := by
  change fderiv ℂ (fun z i => χ z i) y v i = _
  rw [fderiv_pi h]
  rfl

end bounded_height_framework.main_multivariable_approximation.frame_polynomial_evaluation
