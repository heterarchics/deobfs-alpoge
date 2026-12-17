module
public import Proofs.deformation_gaussian_theta
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def linear_form_from_coefficients [Fintype ι] (a : Fin d → ι → ℂ) : Fin d → MvPolynomial ι ℂ :=
  fun j => ∑ i, C (a j i) * X i

def fiber_of_zero_locus (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (s : Fin d → ℂ) : Set (ι → ℂ) :=
  {x | x ∈ zeroLocus ℂ P ∧ ∀ j, eval x (coord j) = s j}

def coordinate_map_locally_injective (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (x : ι → ℂ) : Prop :=
  ∃ O ∈ nhds x, Set.InjOn (fun y j => eval y (coord j)) (zeroLocus ℂ P ∩ O)

def coordinates_integral_dependent (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ) : Prop :=
  (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P) ∧
    ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, eval_poly_at_point_gaussian_theta_transformations E (fun j => eval x (coord j)) (x i) = 0

def generic_finiteness_statement : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ) (sep : MvPolynomial ι ℂ)
      (p : ι → ℂ), coordinates_integral_dependent P coord → p ∈ zeroLocus ℂ P →
      (∀ x ∈ fiber_of_zero_locus P coord (fun j => eval p (coord j)), eval x h ≠ 0) →
      Set.InjOn (fun x => eval x sep) (fiber_of_zero_locus P coord (fun j => eval p (coord j))) →
      (∀ᶠ s in nhds (fun j => eval p (coord j)), (fiber_of_zero_locus P coord s).ncard ≤
        (fiber_of_zero_locus P coord (fun j => eval p (coord j))).ncard) →
      ∃ 𝒢 : coordinate_change_data ι d, 𝒢.coord = coord ∧ 𝒢.sep = sep ∧ 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h ∧
        eval (𝒢.coord_change_map p) 𝒢.field_sum_sq_bound ≠ 0

def fiber_cardinality_upper_semi_continuity : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ), coordinates_integral_dependent P coord →
    p ∈ zeroLocus ℂ P →
    (∀ x ∈ fiber_of_zero_locus P coord (fun j => eval p (coord j)), coordinate_map_locally_injective P coord x) →
      ∀ᶠ s in nhds (fun j => eval p (coord j)), (fiber_of_zero_locus P coord s).ncard ≤
        (fiber_of_zero_locus P coord (fun j => eval p (coord j))).ncard

def dimension_bound_from_local_parametrization_gaussian_theta_transformations_3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d), P.IsPrime → 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        Module.finrank ℂ E ≤ d

def generic_property_almost_everywhere : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d), P.IsPrime → 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h →
      ∀ᵐ a : Fin d → ι → ℂ, coordinates_integral_dependent P (linear_form_from_coefficients a)

def generic_uniqueness_of_point : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d), P.IsPrime → 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h →
    ∀ (g : MvPolynomial ι ℂ) (p : ι → ℂ), g ∉ P → ∀ᵐ a : Fin d → ι → ℂ,
      ∀ x ∈ fiber_of_zero_locus P (linear_form_from_coefficients a) (fun j => eval p (linear_form_from_coefficients a j)), eval x g = 0 →
        x = p

def generic_separation_property : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : coordinate_change_data ι d), P.IsPrime → 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h → ∀ p : ι → ℂ,
      ∀ᵐ a : Fin d → ι → ℂ, ∀ q ∈ fiber_of_zero_locus P (linear_form_from_coefficients a) (fun j => eval p (linear_form_from_coefficients a j)),
        q ≠ p → eval (𝒢.coord_change_map q) 𝒢.field_sum_sq_bound ≠ 0 → coordinate_map_locally_injective P (linear_form_from_coefficients a) q

def generic_membership_from_parametrization_gaussian_theta_transformations_3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
      Module.finrank ℂ E ≤ d →
        ∀ᵐ a : Fin d → ι → ℂ, coordinate_map_locally_injective P (linear_form_from_coefficients a) (Φ w₀)

def main_implication_chain_gaussian_theta_transformations_10 : Prop :=
  generic_smoothness_property → generic_finiteness_statement → fiber_cardinality_upper_semi_continuity →
    dimension_bound_from_local_parametrization_gaussian_theta_transformations_3 → generic_property_almost_everywhere → generic_uniqueness_of_point → generic_separation_property →
    generic_membership_from_parametrization_gaussian_theta_transformations_3 → local_analytic_isomorphism_statement

end bounded_height_framework_2.gaussian_theta_transformations
