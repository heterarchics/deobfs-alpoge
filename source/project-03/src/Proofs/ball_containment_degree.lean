module
public import Proofs.poly_coefficient_norms

@[expose] public section

namespace bounded_height_framework.bounded_integral_presentation.smooth_algebra_and_nullstellensatz
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

variable {σ τ : Type}

theorem poly_degree_monotone_algebraic_independence_bounding {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g' P :=
  (bounded_poly_closure_properties_holds σ σ g g' P P).1 hg hP

theorem coeff_bound_zero_coefficient_bound_shift (g : ℕ) : main_estimates_and_descent g (0 : MvPolynomial σ ℤ) :=
  (bounded_poly_closure_properties_holds σ σ g g 0 0).2.1

theorem coeff_bound_mul_coefficient_bound_shift {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (hQ : main_estimates_and_descent g' Q) :
    main_estimates_and_descent (g + g') (P * Q) :=
  (bounded_poly_closure_properties_holds σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem pderiv_height {g : ℕ} {P : MvPolynomial σ ℤ} (hP : main_estimates_and_descent g P) (i : σ) :
    main_estimates_and_descent (2 * g) (pderiv i P) :=
  (bounded_poly_closure_properties_holds σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem rename_preserves_bound_admissible_structure_main_existence {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : main_estimates_and_descent g P) :
    main_estimates_and_descent g (rename f P) :=
  (bounded_poly_closure_properties_holds σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

end bounded_height_framework.bounded_integral_presentation.smooth_algebra_and_nullstellensatz
