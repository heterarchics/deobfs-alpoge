module
public import Proofs.simultaneous_vanishing_lift_3
public import Proofs.kahler_wedge_period_integral
public import Proofs.gaussian_theta_height_bound_3
public import Proofs.abelian_surface_height_bound
public import Proofs.effective_height_bound_2
public import Proofs.gaussian_theta_ideals

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds

open NumberField IsDedekindDomain Height Module

def level_function_existence (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ field_extension_degree_bound_gaussian_theta_transformations g M hM (N g M)

def level_function_with_bounds (L : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ 0 < b g M ∧ field_extension_degree_bound_gaussian_theta_transformations g M hM (N g M) ∧
      lower_bound_on_supremum g M (b g M) ∧ range_membership_from_ae_constancy g M hM ∧
      algebraic_independence_rank_property g M hM (δ g M) ∧ injectivity_property_holds g M hM

def counting_error_term (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) (g M d : ℕ) : ℝ :=
  d * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
    Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))

def height_bound_property_height_discriminant_degree_bounds (L : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ →
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* ℂ) (y : derivation_rank_kernel_structure g M → K),
      finrank ℚ K = d → proportional_to_embedding i (theta_series_zero_linear_term M τ) y →
      (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → ideal_base_change_property K i τ M →
      ∀ (F : Type) [Field F] [Algebra K F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) K →ₐ[K] F),
        kernel_equals_evaluation_ideal K i τ M F ρ → ∀ m : transcendence_basis_data_gaussian_theta_transformations K (intermediate_field_from_ratio hM ρ) g, m.analytic_extension_into_cone →
          m.adjusted_height ≤ ((2 * logHeight y + C g M d : ℝ) : EReal)

def discriminant_error_term (D d : ℕ) : ℝ :=
  D * d * (Real.log D + Real.log D.factorial)

def discriminant_bound_property_height_discriminant_degree_bounds_2 (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
          C D d

def galois_extension_degree_bound (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, 0 < D M g d ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : proper_integral_group_scheme K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → symmetric_positive_definite_complex_matrix Ω → A.has_periodicity_condition σ Ω →
      (∀ w ∉ S, A.galois_triviality_on_torsion w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : derivation_rank_kernel_structure A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D M g d ∧ i.comp (algebraMap K L) = σ ∧
        proportional_to_embedding i (theta_series_zero_linear_term M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.galois_triviality_extends_to_L (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
          (((D M g d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def explicit_degree_bound_height_discriminant_degree_bounds (M g d : ℕ) : ℕ :=
  ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2

def height_bound_with_density (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n d : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : proper_integral_group_scheme K),
    finrank ℚ K = d → A.dim = g → A.is_abelian_variety →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.galois_triviality_on_torsion w) →
    ∀ m : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin g, m.analytic_extension_into_cone →
      m.adjusted_height ≤ (((g + 1 / (n + 1 : ℝ)) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C g n d : ℝ) :
          EReal)

def explicit_height_constant_height_discriminant_degree_bounds (M₀ : ℕ → ℕ → ℕ) (h_chart_nonvanishing : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (construction_data_bounded_families_cusp_forms : ℕ → ℕ → ℝ) (g n d : ℕ) : ℕ :=
  ⌈(g + 1 / (n + 1 : ℝ)) * |construction_data_bounded_families_cusp_forms (D (8 * M₀ g n) g d) d| +
    ∑ d' ∈ Finset.range (D (8 * M₀ g n) g d * d + 1), (h_chart_nonvanishing g n (8 * M₀ g n) d' : ℝ)⌉₊

def combined_height_bound_height_discriminant_degree_bounds : Prop :=
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), level_function_with_bounds L N δ b →
    (∀ g, 0 < R g) → (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → algebraic_element_in_base_field_gaussian_theta_transformations_2 g M hM) →
      height_bound_property_height_discriminant_degree_bounds (fun g => L g * R g) (counting_error_term N δ b)

def discriminant_bound_with_explicit_error_height_discriminant_degree_bounds : Prop := discriminant_bound_property_height_discriminant_degree_bounds_2 discriminant_error_term

def degree_bound_with_explicit_formula : Prop := galois_extension_degree_bound explicit_degree_bound_height_discriminant_degree_bounds

def main_height_bound_theorem_height_discriminant_degree_bounds_2 : Prop :=
  ∀ (M₀ : ℕ → ℕ → ℕ) (h_chart_nonvanishing : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (construction_data_bounded_families_cusp_forms : ℕ → ℕ → ℝ),
    height_bound_with_primitive_root_gaussian_theta_transformations_3 M₀ h_chart_nonvanishing → galois_extension_degree_bound D → main_conclusion_statement_gaussian_theta_transformations →
      height_lower_bound_lifting → discriminant_bound_property_height_discriminant_degree_bounds_2 construction_data_bounded_families_cusp_forms → integrality_range_property →
        algebraic_independence_transfer_gaussian_theta_transformations_2 → height_bound_with_density (explicit_height_constant_height_discriminant_degree_bounds M₀ h_chart_nonvanishing D construction_data_bounded_families_cusp_forms)

end bounded_height_framework_2.gaussian_theta_transformations.height_discriminant_degree_bounds
