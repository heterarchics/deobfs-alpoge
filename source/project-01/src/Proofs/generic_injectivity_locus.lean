module
public import Proofs.generic_fiber_geometry

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def common_zero_set_gaussian_theta_transformations (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) : Set (ι → ℂ) :=
  {x | (∀ i, eval_poly_at_point_gaussian_theta_transformations (E i) (fun j => eval x (coord j)) (x i) = 0) ∧
    eval (fun j => eval x (coord j)) N = 0}

def projective_shift_map [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) : Fin d → ℂ :=
  fun j => -(∑ i, b j i * (x i - p i)) / (x i₀ - p i₀)

def prime_ideal_transfer_gaussian_theta_transformations : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d), P.IsPrime → 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h →
    ∀ g : MvPolynomial ι ℂ, g ∉ P → ∃ N : MvPolynomial (Fin d) ℂ, N ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval x g = 0 → eval (𝒢.coord_change_map x) N = 0

def monic_zero_locus_separation_gaussian_theta_transformations_3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ (p : ι → ℂ) (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ common_zero_set_gaussian_theta_transformations coord E N, x i₀ ≠ p i₀ → eval (projective_shift_map b p i₀ x) R = 0

def closed_set_generic_injectivity : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (S : Set (ι → ℂ)) (p : ι → ℂ), IsClosed S →
    (∀ (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ S, x i₀ ≠ p i₀ → eval (projective_shift_map b p i₀ x) R = 0) →
    ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ S, (∀ j, eval x (linear_form_from_coefficients a j) = eval p (linear_form_from_coefficients a j)) →
      x = p

def monic_zero_locus_generic_injectivity : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ p : ι → ℂ, ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ common_zero_set_gaussian_theta_transformations coord E N,
      (∀ j, eval x (linear_form_from_coefficients a j) = eval p (linear_form_from_coefficients a j)) → x = p

def closed_to_monic_implication_gaussian_theta_transformations_3 : Prop :=
  closed_set_generic_injectivity → monic_zero_locus_separation_gaussian_theta_transformations_3 →
    monic_zero_locus_generic_injectivity

def prime_to_monic_implication_gaussian_theta_transformations_3 : Prop :=
  prime_ideal_transfer_gaussian_theta_transformations → monic_zero_locus_generic_injectivity → generic_uniqueness_of_point

end bounded_height_framework_2.gaussian_theta_transformations
