import Proofs.dual_number_product_coeff
import Proofs.mv_poly_l1_norm

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds
open bounded_height_framework bounded_height_framework.V bounded_height_framework.V.padic_derivative_nondegeneracy
namespace vandermonde_main_results
open bounded_height_framework.V.padic_derivative_nondegeneracy.vandermonde_main_results
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

namespace roots_implies_dual

def lift_poly_with_tau_coefficients {d : ℕ} {τ : Type} (u : Fin d → τ) : Polynomial (MvPolynomial τ ℤ) :=
  Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (X (u i)) * Polynomial.X ^ (i : ℕ)

theorem coeff_vandermonde_is_integer {d : ℕ} {τ : Type} (u : Fin d → τ) (k : ℕ) :
    main_estimates_and_descent (d + 2) ((lift_poly_with_tau_coefficients u).coeff k) := by
  have h₁ : main_estimates_and_descent (d + 1) ((Polynomial.X ^ d : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
    rw [Polynomial.coeff_X_pow]
    split_ifs
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (g := 1) (by omega)
        (by simpa using height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_C_polynomial_l1_norm_height (σ := τ) (g := 1) (m := 1)
              (by norm_num))
    · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _
  have h₂ : main_estimates_and_descent (d + 1)
      ((∑ i : Fin d, Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k) := by
    rw [Polynomial.finsetSum_coeff]
    have h := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.sum_polynomial_norm_height_bounds (g := 1) Finset.univ
      (fun i : Fin d => (Polynomial.C (X (u i) : MvPolynomial τ ℤ) * Polynomial.X ^
          (i : ℕ)).coeff k)
      (fun i _ => by
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs
        · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_X_variable _
        · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _)
    rw [Finset.card_univ, Fintype.card_fin, add_comm] at h
    exact h
  rw [lift_poly_with_tau_coefficients, Polynomial.coeff_add]
  exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2
      (by omega) (height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.add_preserves_height_bound h₁ h₂)

theorem vandermonde_factors_as_linear {d : ℕ} {τ A : Type} [CommRing A] [Nontrivial A] (u : Fin d → τ)
    (z : Fin d → A) (y : τ → A)
    (hy : y ∘ u = vandermonde_main_results.fst_divisor_height z) :
    (lift_poly_with_tau_coefficients u).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom =
      ∏ a, (Polynomial.X - Polynomial.C (z a)) := by
  set P : Polynomial A := ∏ a, (Polynomial.X - Polynomial.C (z a)) with hP
  have h_nat_degree_bound : P.Monic := Polynomial.monic_prod_of_monic _ _ fun a _
      => Polynomial.monic_X_sub_C (z a)
  have total_coeff_degree : P.natDegree = d := by
    rw [hP, Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
    simp
  conv_rhs => rw [h_nat_degree_bound.as_sum, total_coeff_degree, ← Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.C (P.coeff i) * Polynomial.X ^ i) d]
  rw [lift_poly_with_tau_coefficients, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  congr 2
  have := congrFun hy i
  simp only [Function.comp_apply] at this
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, this, vandermonde_main_results.fst_divisor_height, hP]

theorem option_equiv_left_eval_compat_vandermonde_coefficients {τ A : Type} [CommRing A] (x : A) (y : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    ((optionEquivLeft ℤ τ H).map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom).eval x =
      aeval (fun o : Option τ => o.elim x y) H := by
  simp only [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

end roots_implies_dual

open roots_implies_dual in
theorem vandermonde_main_theorem : vandermonde_main_results.roots_implies_dual := by
  intro _ g d τ u H hH
  classical
  have hh : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ τ H) :=
      height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.option_equiv_preserves_property_polynomial_norm_height_bounds hH
  refine ⟨Polynomial.resultant (lift_poly_with_tau_coefficients u) (optionEquivLeft ℤ τ H) d g, ?_, ?_⟩
  · have hM : ∀ i j, main_estimates_and_descent (d + g + 2)
      (Polynomial.sylvester (lift_poly_with_tau_coefficients u) (optionEquivLeft ℤ τ H) d g i j) := by
      intro i j
      induction j using Fin.addCases with
      | left j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
        split_ifs
        · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by omega) (hh.2 _)
        · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _
      | right j₁ =>
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
        split_ifs
        · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 (by omega) (coeff_vandermonde_is_integer u _)
        · exact height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.of_zero_x _
    have det_bound_divisibility := height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.gheight_matrix_det _ hM
    rw [Fintype.card_fin] at det_bound_divisibility
    refine height_bound_framework_3.derivation_height_bounds.polynomial_l1_norm_height.height_bound_monotonicity_resultant_height_bounds_2 ?_ det_bound_divisibility
    nlinarith
  · intro A _ z y hy
    rcases subsingleton_or_nontrivial A with hA | hA
    · exact Subsingleton.elim _ _
    set φ : MvPolynomial τ ℤ →+* A := (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] A).toRingHom with hφ
    have hle : ((optionEquivLeft ℤ τ H).map φ).natDegree ≤ g :=
        Polynomial.natDegree_map_le.trans hh.1
    have total_coeff_degree : (∏ a, (Polynomial.X - Polynomial.C (z a))).natDegree = d := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun a _ => Polynomial.monic_X_sub_C (z a)]
      simp
    have H_product_rule := Polynomial.resultant_prod_left Finset.univ
        (fun a => Polynomial.X - Polynomial.C (z a))
      ((optionEquivLeft ℤ τ H).map φ) g (by simp) hle
    rw [total_coeff_degree] at H_product_rule
    calc aeval y (Polynomial.resultant (lift_poly_with_tau_coefficients u) (optionEquivLeft ℤ τ H) d g)
        = φ (Polynomial.resultant (lift_poly_with_tau_coefficients u) (optionEquivLeft ℤ τ H) d g) := rfl
      _ = Polynomial.resultant ((lift_poly_with_tau_coefficients u).map φ) ((optionEquivLeft ℤ τ H).map φ) d g :=
          (Polynomial.resultant_map_map _ _ _ _ φ).symm
      _ = ∏ a, aeval (fun o : Option τ => o.elim (z a) y) H := by
          rw [hφ, vandermonde_factors_as_linear u z y hy, ← hφ, H_product_rule]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [Polynomial.natDegree_X_sub_C, Polynomial.resultant_X_sub_C_left _ _ _ hle, hφ,
            option_equiv_left_eval_compat_vandermonde_coefficients]

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.vandermonde_main_results
