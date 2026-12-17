module
public import Proofs.kaehler_differential_forms

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open NumberField IsDedekindDomain Module

def height_bounded_by_finrank_def (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  bounded_dim_predicate C fun K _ _ _ m H => m.adjusted_height ≤ ((finrank ℚ K * H : ℝ) : EReal)

def existence_of_curves : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : geometrically_integral_proper_over_spec K)
  (S : Finset (HeightOneSpectrum (𝓞 K))) (m : transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim), A.dim = g ∧
    A.is_abelian_variety ∧ (∀ w ∉ S, A.galois_triviality_on_torsion w) ∧ m.place_good_condition ∧
    ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L), ∃ (A' : geometrically_integral_proper_over_spec L)
      (ψ : A.functionField_abelian_scheme_morphisms →+* A'.functionField_abelian_scheme_morphisms), commuting_square_compatible a (algebraMap K _) (algebraMap L _) ψ

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
