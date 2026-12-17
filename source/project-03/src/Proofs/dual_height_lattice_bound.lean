module
public import Proofs.kaehler_differential_forms

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.Dual
open AlgebraicGeometry NumberField IsDedekindDomain Module smooth_frame_approximation_height_bounds

def dual_height_bound_scheme (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : geometrically_integral_proper_over_spec K),
    transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K)
    (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.galois_triviality_on_torsion w) →
    ∀ m : transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim, m.place_good_condition → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def dual_bound_via_lattice (C : ℕ → ℕ → ℕ → ℕ) : Prop := dual_height_bound_scheme C fun K _ _ A m H =>
  base_change_transfer K A.functionField_abelian_scheme_morphisms fun L' K' _ _ _ _ _ =>
    height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K')) H

def dual_bound_via_extension (C : ℕ → ℕ → ℕ → ℕ) : Prop := dual_height_bound_scheme C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : geometrically_integral_proper_over_spec L') [Algebra A.functionField_abelian_scheme_morphisms A'.functionField_abelian_scheme_morphisms],
    commuting_square_compatible (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.functionField_abelian_scheme_morphisms A'.functionField_abelian_scheme_morphisms) →
      ∀ 𝒩 : smooth_model_structure A' (𝓞 L'), 𝒩.unique_extension_property_neron_model_extension_sets ∨ IsProper 𝒩.hom →
        height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.coeff_submodule (m.canonical_kahler_generator L' A'.functionField_abelian_scheme_morphisms)) H

def dual_bound_linear_in_height (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  dual_height_bound_scheme C fun K _ _ _ m H => m.adjusted_height ≤ ((finrank ℚ K * H : ℝ) : EReal)

def rank_one_lattice_existence : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K),
    (∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.galois_triviality_on_torsion w) ∧
    ∃ m : transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim, m.place_good_condition ∧ ∀ m' : transcendence_basis_data_gaussian_theta_transformations K A.functionField_abelian_scheme_morphisms A.dim,
      m'.place_good_condition ↔ ∃ a : K, m'.canonical_kahler_generator K A.functionField_abelian_scheme_morphisms = algebraMap K A.functionField_abelian_scheme_morphisms a • m.canonical_kahler_generator K A.functionField_abelian_scheme_morphisms

end bounded_height_framework.gaussian_theta_transformations.Dual
