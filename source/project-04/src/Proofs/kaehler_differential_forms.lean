module
public import Proofs.transcendence_weight_valuation
public import Proofs.proper_integral_group_scheme

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors

section differential_operator_structure
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def differential_form_generated_by (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)

def is_adic_ring_condition (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def integral_form_conductor_set (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, is_adic_ring_condition L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    differential_form_generated_by L O (algebraMap L K c • ω)}
end differential_operator_structure

variable {L : Type} [Field L]

structure smooth_model_structure (A : geometrically_integral_proper_over_spec L) (R : Type) [CommRing R] [Algebra R L] where
  left : Scheme.{0}
  hom : left ⟶ Spec (.of R)
  smooth : Smooth hom
  separated : IsSeparated hom
  quasi_compact_hyp : QuasiCompact hom
  lifted_polynomial : A.toOver.left ⟶ left
  isPullback : IsPullback lifted_polynomial A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))

namespace smooth_model_structure
variable {A : geometrically_integral_proper_over_spec L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : smooth_model_structure A R)

def unique_extension_property_neron_model_extension_sets : Prop := ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
  Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
    ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' → ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.lifted_polynomial

def germ_image_set (z : 𝒩.left) : Set A.function_field_adjoin :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.lifted_polynomial ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.lifted_polynomial ⁻¹ᵁ U) (𝒩.lifted_polynomial.app U s)}

def annihilator_set {g : ℕ} (ω : ⋀[A.function_field_adjoin]^g Ω[A.function_field_adjoin⁄L]) : Set L :=
  {c | ∀ z, differential_form_generated_by L (𝒩.germ_image_set z) (algebraMap L A.function_field_adjoin c • ω)}
end smooth_model_structure

def universal_property_over_localizations (P : ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : geometrically_integral_proper_over_spec L),
    smooth_model_structure A R → Prop) : Prop :=
  ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L] [IsScalarTower (𝓞 L) R L]
    (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : geometrically_integral_proper_over_spec L) (𝒩 : smooth_model_structure A R), P L R A 𝒩

def model_conductor_agreement : Prop := universal_property_over_localizations fun L R _ _ _ A 𝒩 => 𝒩.unique_extension_property_neron_model_extension_sets ∨ IsProper 𝒩.hom →
  ∀ g, finrank A.function_field_adjoin Ω[A.function_field_adjoin⁄L] = g → ∀ ω : ⋀[A.function_field_adjoin]^g Ω[A.function_field_adjoin⁄L],
    𝒩.annihilator_set ω = integral_form_conductor_set L R ω

variable [NumberField L]

def height_bound_condition_smooth_frame_approximation_height_bounds {K L' : Type} [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (𝔞 : Set L') (H : ℝ) : Prop := ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Set L') = 𝔞 ∧
  -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
    (∑ s : L →+* ℂ, Real.log (m.embedding_weight_integral s).toReal / 2) / finrank ℚ L) ≤ H

def base_change_transfer (L K : Type) [Field L] [Field K] [Algebra L K]
    (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁), ∀ (L' K' : Type) [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] (b : L₁ →+* L'),
    commuting_square_compatible (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') → P L' K'

def bounded_height_functional (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : geometrically_integral_proper_over_spec K),
    transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : geometrically_integral_proper_over_spec K),
    A.is_abelian_variety → ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.galois_triviality_on_torsion w) →
    ∀ m : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim, m.integrality_condition_valuation_transcendence → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def height_bound_via_transfer_smooth_frame_approximation_height_bounds (C : ℕ → ℕ → ℕ → ℕ) : Prop := bounded_height_functional C fun K _ _ A m H =>
  base_change_transfer K A.function_field_adjoin fun L' K' _ _ _ _ _ =>
    height_bound_condition_smooth_frame_approximation_height_bounds m (integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K')) H

def existence_of_integral_extension_with_property (C : ℕ → ℕ → ℕ → ℕ) : Prop := bounded_height_functional C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : geometrically_integral_proper_over_spec L') [Algebra A.function_field_adjoin A'.function_field_adjoin],
    commuting_square_compatible (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.function_field_adjoin A'.function_field_adjoin) →
      ∀ 𝒩 : smooth_model_structure A' (𝓞 L'), 𝒩.unique_extension_property_neron_model_extension_sets ∨ IsProper 𝒩.hom →
        height_bound_condition_smooth_frame_approximation_height_bounds m (𝒩.annihilator_set (m.canonical_kahler_generator L' A'.function_field_adjoin)) H

end bounded_height_framework.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
