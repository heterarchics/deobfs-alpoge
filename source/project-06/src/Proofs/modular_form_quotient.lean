module
public import Proofs.orbital_weight_coefficient
public import Proofs.elliptic_invariants_lattice

@[expose] public section

namespace valuation_height_bounds_3

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

noncomputable def fourier_transform_on_matrices (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  ((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (matrix_trace_product_adjugate X Y) * f Y

def coefficient_structure_def (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (A : ℕ)
    (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  ∀ X, qparam_expansion_property p A (F X) (fun k => c ((k : ℤ) - A) X) ∧
    (∀ m : ℤ, m < -(A : ℤ) → c m X = 0) ∧ ∀ m : ℤ, (m : ZMod p) ≠ -X.det → c m X = 0

def weakly_holomorphic_modular_form (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  (∃ A c, coefficient_structure_def F A c) ∧
    ∀ X τ, F X (ModularGroup.S • τ) = fourier_transform_on_matrices (fun Y => F Y τ) X

def rational_weak_modular_form (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) : Prop :=
  weakly_holomorphic_modular_form F ∧ ∃ (A d : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 0 < d ∧
    coefficient_structure_def F A c ∧ ∀ m X, ∃ z : ℤ, c m X = z / d

def negative_index_coefficient_relation (F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (P : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) : Prop :=
  ∃ A c, coefficient_structure_def F A c ∧ ∀ (m : ℕ) X, c (-(m : ℤ)) X = (P (m, X) : ℂ)

variable (p) in
noncomputable def weak_form_relation_submodule : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ {P | ∃ F, rational_weak_modular_form F ∧ negative_index_coefficient_relation F P}

variable (p) in
noncomputable def determinant_relation_submodule : Submodule ℚ (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) :=
  Submodule.span ℚ
    ({P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), (m : ZMod p) ≠ X.det ∧ P = Finsupp.single (m, X) 1} ∪
      {P | ∃ (m : ℕ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)), P = Finsupp.single (m, X) 1 - Finsupp.single (m, -X) 1})

variable (p) in
abbrev quotient_space : Type :=
  (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) ⧸ (weak_form_relation_submodule p ⊔ determinant_relation_submodule p)

def eigenform_coefficient_property_def (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) : Prop :=
  (∀ X, qparam_expansion_property p 0 (G X) (fun m => g m X)) ∧
    (∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) ∧
    ∀ X τ, G X (ModularGroup.S • τ) =
      (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-matrix_trace_product_adjugate X Y) * G Y τ)

def vanishing_sum_condition_def (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (h_world cone_correction : ℕ → ℝ) : Prop :=
  ∀ G g, eigenform_coefficient_property_def G g → HasSum (fun extended_sum_with_sigma : ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) =>
    (extended_weight_vector h_world cone_correction ψ extended_sum_with_sigma.2 extended_sum_with_sigma.1 : ℂ) * g extended_sum_with_sigma.1 extended_sum_with_sigma.2) 0

noncomputable def linear_map_coefficient_extraction (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (m : ℕ)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (lam (Finsupp.single (m, X) 1) : ℂ)

def convolution_sum (A : ℕ) (c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (n : ℤ) : ℂ :=
  ∑ X, ∑ m ∈ Finset.range ((n * p + A).toNat + 1), c (n * p - m) X * g m X

noncomputable def partial_fourier_transform (φ : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : ℂ :=
  (p : ℂ)⁻¹ * ∑ v : Fin 2 → ZMod p,
    φ !![Y 0 0, v 0; Y 1 0, v 1] * ZMod.stdAddChar (v 0 * Y 1 1 - v 1 * Y 0 1)

noncomputable def gl2_orbit_sum
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (Y : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  ∑ h : GL (Fin 2) (ZMod p), if Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) then
    ZMod.stdAddChar (k * (h : Matrix (Fin 2) (Fin 2) (ZMod p)).det) *
      MvPolynomial.aeval (fun zmod_to_int_lift : Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0} =>
        scaled_weierstrass_triple zmod_to_int_lift.1 p ((h : Matrix (Fin 2) (Fin 2) (ZMod p)).adjugate.mulVec zmod_to_int_lift.2.1) τ) f
  else 0

noncomputable def transformed_orbit_sum
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ)
    (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p) (X : Matrix (Fin 2) (Fin 2) (ZMod p))
    (τ : ℍ) : ℂ :=
  partial_fourier_transform (fun Y => gl2_orbit_sum f Y₀ k Y τ) X

noncomputable def normalized_derivative_valuation_height_bounds_5 (P : Polynomial ℂ) (τ : ℍ) : ℂ :=
  (2 * π * Complex.I)⁻¹ * deriv (fun z : ℂ => P.eval (modular_j_invariant_ratio (ofComplex z))) (τ : ℂ)

end valuation_height_bounds_3
