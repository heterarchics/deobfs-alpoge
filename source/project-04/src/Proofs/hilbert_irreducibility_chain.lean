module
public import Proofs.cross_ratio_height_forms
public import Proofs.nondegenerate_form_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_conjectures_and_cross_ratio

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def homogeneous_bivariate_dehomogenization : Prop :=
  ∀ (F : Type) [Field F] (n : ℕ) (D : MvPolynomial (Fin 2) F), D.IsHomogeneous n → ∀ x : Fin (n + 1) → Fin 2 → F,
    pairwise_independent x → (∀ k, eval (x k) D = 0) → D = 0

def relative_primality_property : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : coprime_homogeneous_pair F δ), IsRelPrime (f.form 0) (f.form 1)

def unique_factorization_property_height_conjectures_and_cross_ratio : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : coprime_homogeneous_pair F δ) (P₀ P₁ : MvPolynomial (Fin 2) F), P₀.IsHomogeneous δ →
    P₁.IsHomogeneous δ → P₀ * f.form 1 = P₁ * f.form 0 → ∃ a : F, P₀ = C a * f.form 0 ∧ P₁ = C a * f.form 1

def primality_implies_factorization : Prop := relative_primality_property → unique_factorization_property_height_conjectures_and_cross_ratio

def subfield_scaling_property : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (m n : ℕ) (A : Matrix (Fin m) (Fin n) E) (v : Fin n → F), v ≠ 0 →
    (A.map (E.subtype : E →+* F)).mulVec v = 0 → (∀ w, (A.map (E.subtype : E →+* F)).mulVec w = 0 → ∃ a : F, w = a • v) →
      ∃ c : F, c ≠ 0 ∧ ∀ i, c * v i ∈ E

def coefficient_integrality_property_height_conjectures_and_cross_ratio : Prop :=
  ∀ (F : Type) [Field F] (E : Subfield F) (δ : ℕ) (f : coprime_homogeneous_pair F δ), (∀ t : F, f.degenerate_orbit_condition ![t, 1] → t ∈ E) →
    ¬ f.degenerate_orbit_count_bound (2 * δ + 2) → ∃ c : F, c ≠ 0 ∧ ∀ e m, c * (f.form e).coeff m ∈ E

def bivariate_homogeneous_polynomials : Prop :=
  lift_nonvanishing → nondegenerate_lift_preservation → homogeneous_bivariate_dehomogenization → unique_factorization_property_height_conjectures_and_cross_ratio → subfield_scaling_property → coefficient_integrality_property_height_conjectures_and_cross_ratio

end bounded_height_framework.height_conjectures_and_cross_ratio
