module
public import Mathlib

@[expose] public section

open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups

namespace elliptic_curve_torsion_height

def multivariate_polynomial_homogeneous (A E : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 → logHeight₁ x ≤ 12 / 11 *
    (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
      log (Ideal.absNorm v.asIdeal)) +
    A * (log |(discr F : ℝ)| + finrank ℚ F * (1 + log (finrank ℚ F)) ^ E)

variable {F : Type} [Field F]

abbrev number_field_height (W : WeierstrassCurve F) := (W.baseChange (AlgebraicClosure F)).toAffine.Point

noncomputable def base_tag_true (W : WeierstrassCurve F) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    number_field_height W →+ number_field_height W :=
  Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F)

def no_nontrivial_self_pairs (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), L.g₂ = (W.map σ).c₄ / 12 ∧ L.g₃ = (W.map σ).c₆ / 216 → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def growth_param_conditions (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ number_field_height W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, base_tag_true W σ (e v) = e (g.1 *ᵥ v)

def normalization_structure (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ number_field_height W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, base_tag_true W σ (e v) = e (g.1 *ᵥ v)

def modular_forms_eisenstein_galois (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ (e : (Fin 2 → ZMod p) →+ number_field_height W) (φ : Matrix (Fin 2) (Fin 2) (ZMod p)), Function.Injective e ∧
    φ.trace = 0 ∧ φ.det ≠ 0 ∧ ∀ σ, ∃ M, (∀ v, base_tag_true W σ (e v) = e (M *ᵥ v)) ∧ (M * φ = φ * M ∨ M * φ = -(φ * M))

def rational_cyclic_torsion (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ T : number_field_height W, addOrderOf T = p ∧ ∀ σ, base_tag_true W σ T ∈ AddSubgroup.zmultiples T

def torsion_distribution_bound (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], no_nontrivial_self_pairs W → ∀ p : ℕ, p.Prime →
    (c * finrank ℚ F ^ 4 < p → growth_param_conditions W p ∧ (¬(p : ℤ) ∣ discr F → normalization_structure W p)) ∧
      (c * finrank ℚ F ^ 2 < p → (growth_param_conditions W p ∨ rational_cyclic_torsion W p) ∧ ¬modular_forms_eisenstein_galois W p)

def lifted_basis_structure : Prop := ∀ A E : ℕ, multivariate_polynomial_homogeneous A E → torsion_distribution_bound ((A + E + 10 ^ 80) ^ (10 ^ 10 * (E + 4)))

end elliptic_curve_torsion_height
