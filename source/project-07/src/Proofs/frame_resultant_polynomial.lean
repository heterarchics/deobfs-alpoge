module
public import Proofs.separable_root_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data
open Polynomial NumberField Height Module

abbrev mv_polynomial_rational (M : ℕ) := MvPolynomial (Fin M) ℚ

abbrev mv_polynomial_over_mv (M n : ℕ) := MvPolynomial (Fin n) (mv_polynomial_rational M)

abbrev mv_polynomial_iterated_three (M n : ℕ) := MvPolynomial (Fin n) (mv_polynomial_over_mv M n)

def characteristic_polynomial_template (M : ℕ) : (mv_polynomial_rational M)[X] := X ^ M + ∑ i : Fin M, C (MvPolynomial.X i) * X ^ (i : ℕ)

def monic_polynomial_from_coefficients_frame_multivariate_setup {F : Type} [Field F] {M : ℕ} (b : Fin M → F) : F[X] := X ^ M + ∑ i : Fin M, C (b i) * X ^ (i : ℕ)

def frame_resultant (M : ℕ) : mv_polynomial_rational M := resultant (characteristic_polynomial_template M) (derivative (characteristic_polynomial_template M))

def frame_const_var {M n : ℕ} (i : Fin n) : mv_polynomial_iterated_three M n := MvPolynomial.C (MvPolynomial.X i)

def frame_var {M n : ℕ} (i : Fin n) : mv_polynomial_iterated_three M n := MvPolynomial.X i

def frame_ideal (M n N : ℕ) : Ideal (mv_polynomial_iterated_three M n) :=
  Ideal.span (Set.range fun i : Fin n =>
    frame_var i ^ N - ((characteristic_polynomial_template M).map (algebraMap (mv_polynomial_rational M) (mv_polynomial_iterated_three M n))).eval (frame_const_var i))

section Eval
variable {F : Type} [Field F] [CharZero F] {M n : ℕ}

def eval_coefficients (b : Fin M → F) : mv_polynomial_rational M →+* F := MvPolynomial.eval₂Hom (algebraMap ℚ F) b

def eval_frame_polynomials (b : Fin M → F) (t : Fin n → F) : mv_polynomial_over_mv M n →+* F := MvPolynomial.eval₂Hom (eval_coefficients b) t

def eval_all_vars (b : Fin M → F) (t y : Fin n → F) : mv_polynomial_iterated_three M n →+* F := MvPolynomial.eval₂Hom (eval_frame_polynomials b t) y

end Eval

def frame_height_bound_frame_multivariate_setup {F : Type} [Field F] [NumberField F] {M n : ℕ} (N : ℕ) (C₁ ε C : ℝ) (b : Fin M → F)
    (t y : Fin n → F) : Prop :=
  ratio_mod_p N M * ∑ i, frame_height_of_polynomial_at_point (monic_polynomial_from_coefficients_frame_multivariate_setup b) (t i) ≤
    C₁ * (∑ j, logHeight₁ (b j) + n * finrank ℚ F) +
      ε * (∑ j, logHeight₁ (b j) + ∑ i, logHeight₁ (t i) + ∑ i, logHeight₁ (y i)) +
        C * (1 + Real.log |(discr F : ℝ)|)

end bounded_height_framework.height_bound_conjectures.Frame.matrix_filtration_data
