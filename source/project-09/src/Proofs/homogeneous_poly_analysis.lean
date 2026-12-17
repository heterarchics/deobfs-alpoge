import Proofs.gram_determinant_potential

noncomputable section

open Filter Topology

namespace bounded_height_framework.main_multivariable_approximation.homogeneous_poly_analysis

variable {N : ℕ}

private theorem mv_poly_eval_has_strict_fderiv_homogeneous_poly_analysis (p : MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    HasStrictFDerivAt (fun z : complex_vector_main_multivariable_approximation N => MvPolynomial.eval z p)
      (∑ i, MvPolynomial.eval y (MvPolynomial.pderiv i p) •
        (ContinuousLinearMap.proj i : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ)) y := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasStrictFDerivAt_const (𝕜 := ℂ) a y
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    have hX : HasStrictFDerivAt (fun z : complex_vector_main_multivariable_approximation N => z i) (ContinuousLinearMap.proj i : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ) y :=
      (ContinuousLinearMap.proj i : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ).hasStrictFDerivAt
    convert hp.mul hX using 1
    · funext z; simp
    · ext v
      simp [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, Finset.mul_sum, mul_comm]
      simp only [apply_ite (MvPolynomial.eval y), map_zero, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact congrArg _ (Finset.sum_congr rfl fun x _ => by ring)

theorem mv_poly_eval_fderiv_is_dot_product (p : MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    ∃ L : complex_vector_main_multivariable_approximation N →L[ℂ] ℂ, HasStrictFDerivAt (fun z : complex_vector_main_multivariable_approximation N => MvPolynomial.eval z p) L y ∧
      ∀ v, L v = braid_vector p y ⬝ᵥ v := by
  refine ⟨_, mv_poly_eval_has_strict_fderiv_homogeneous_poly_analysis p y, fun v => ?_⟩
  simp [braid_vector, dotProduct]

theorem mv_poly_analytic (p : MvPolynomial (Fin N) ℂ) (y : complex_vector_main_multivariable_approximation N) :
    AnalyticAt ℂ (fun z : complex_vector_main_multivariable_approximation N => MvPolynomial.eval z p) y :=
  AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (complex_vector_main_multivariable_approximation N)) p y (Set.mem_univ y)

theorem homogeneous_poly_eval_scaling_homogeneous_poly_analysis {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : complex_vector_main_multivariable_approximation N) :
    MvPolynomial.eval (c • y) p = c ^ d * MvPolynomial.eval y p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have total_coeff_degree := hp (MvPolynomial.mem_support_iff.mp hs)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∑ i, s i = d := by
    rw [← total_coeff_degree]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring

theorem homogeneous_poly_gradient_scaling {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ) (y : complex_vector_main_multivariable_approximation N) :
    braid_vector p (c • y) = c ^ (d - 1) • braid_vector p y := by
  funext i
  simp only [braid_vector, Pi.smul_apply, smul_eq_mul]
  exact homogeneous_poly_eval_scaling_homogeneous_poly_analysis hp.pderiv c y

theorem euler_homogeneous_polynomial {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (y : complex_vector_main_multivariable_approximation N) :
    braid_vector p y ⬝ᵥ y = d * MvPolynomial.eval y p := by
  have h := congrArg (MvPolynomial.eval y) hp.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at h
  rw [← h]
  simp [braid_vector, dotProduct, mul_comm]

end bounded_height_framework.main_multivariable_approximation.homogeneous_poly_analysis
