module
public import Proofs.dual_height_lattice_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open NumberField IsDedekindDomain Module smooth_frame_approximation_height_bounds

def derivation_restrictions_and_valuation (K : Type) [Field K] [NumberField K] (A : proper_integral_group_scheme K) (m : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim)
    (H : ℝ) : Prop := height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set K (𝓞 K) (m.canonical_kahler_generator K A.function_field_adjoin)) H ∧
  ∀ 𝒩 : smooth_model_structure A (𝓞 K), 𝒩.unique_extension_property_neron_model_extension_sets → height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.annihilator_set (m.canonical_kahler_generator K A.function_field_adjoin)) H

def uniform_height_bound_statement_valuation_extension_main_theorems (C : ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : proper_integral_group_scheme K),
    transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim → ℝ → Prop) : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : proper_integral_group_scheme K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.galois_triviality_on_torsion w) →
    ∀ m : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim, m.analytic_extension_into_cone → P K A m (C A.dim (finrank ℚ K) *
      (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|))

def height_bound_with_error_valuation_extension_main_theorems (C : ℕ → ℕ → ℕ) : Prop := uniform_height_bound_statement_valuation_extension_main_theorems C fun K _ _ A m E => ∀ H,
  (base_change_transfer K A.function_field_adjoin fun L' K' _ _ _ _ _ => height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K')) H) →
    derivation_restrictions_and_valuation K A m (H + E)

def uniform_height_bound_def (C : ℕ → ℕ → ℕ) : Prop := uniform_height_bound_statement_valuation_extension_main_theorems C derivation_restrictions_and_valuation

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
