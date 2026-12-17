module
public import Proofs.generic_fiber_geometry

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {ι : Type}

def homogeneous_component_zero_locus (P : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {v | ∀ f ∈ P, eval v (homogeneousComponent f.totalDegree f) = 0}

def coordinate_monomial_dependence (P : Ideal (MvPolynomial ι ℂ)) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ) :
    Prop :=
  ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
    ∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations E (fun j => eval x (coord j)) (x i) = 0

def injective_linear_implies_dependence : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ) (a : Fin d → ι → ℂ),
    (∀ v ∈ homogeneous_component_zero_locus P, (∀ j, ∑ i, a j i * v i = 0) → v = 0) →
      coordinate_monomial_dependence P (linear_form_from_coefficients a)

def almost_everywhere_injective : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d), P.IsPrime → 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h →
      ∀ᵐ a : Fin d → ι → ℂ, ∀ v ∈ homogeneous_component_zero_locus P, (∀ j, ∑ i, a j i * v i = 0) → v = 0

def nonvanishing_polynomial_evaluation_gaussian_theta_transformations : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d) (coord : Fin d → MvPolynomial ι ℂ), P.IsPrime →
    𝒢.good_frame_structure_algebraic_number_theory_minkowski P h → coordinate_monomial_dependence P coord →
      ∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P

def main_theorem_implication_gaussian_theta_transformations : Prop :=
  injective_linear_implies_dependence → almost_everywhere_injective → nonvanishing_polynomial_evaluation_gaussian_theta_transformations → generic_property_almost_everywhere

end bounded_height_framework_2.gaussian_theta_transformations
