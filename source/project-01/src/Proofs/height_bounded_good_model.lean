module
public import Proofs.kaehler_differential_forms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open NumberField IsDedekindDomain Module

def height_bounded_by_finrank_def (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  bounded_dim_predicate C fun K _ _ _ m H => m.adjusted_height ≤ ((finrank ℚ K * H : ℝ) : EReal)

def integral_generator_norm : Prop := ∀ g, ∃ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField K) (A : proper_integral_group_scheme K)
  (S : Finset (HeightOneSpectrum (𝓞 K))) (m : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim), A.dim = g ∧
    A.is_abelian_variety ∧ (∀ w ∉ S, A.galois_triviality_on_torsion w) ∧ m.analytic_extension_into_cone ∧
    ∀ (L : Type) [Field L] [NumberField L] (a : K →+* L), ∃ (A' : proper_integral_group_scheme L)
      (ψ : A.function_field_adjoin →+* A'.function_field_adjoin), commuting_square_compatible a (algebraMap K _) (algebraMap L _) ψ

end bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
