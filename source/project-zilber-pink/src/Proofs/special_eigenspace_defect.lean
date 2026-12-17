import Proofs.almost_complex_structure
import Proofs.irreducible_component_dimension_2

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix Complex almost_complex_lattice_automorphic

variable {n : ℕ}

def bounded_of_le (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def to_onnf_abbrev (L : structure_alt_jac n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) :=
  {x | ad L R (bounded_of_le R w) *ᵥ x = (k : R) • x}

structure theta_structure_torus_fourier_theta_series (n : ℕ) where
  L : structure_alt_jac n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : ad L ℚ w * (ad L ℚ w - 1) * (ad L ℚ w - 2) = 0
  exists_commute : ∀ x ∈ to_onnf_abbrev L w ℚ 0, x ⬝ᵥ transpose_relation L ℚ *ᵥ w = 0 → ∀ s ∈ to_onnf_abbrev L w ℚ 2, ad L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ to_onnf_abbrev L w ℚ 2

variable (D : theta_structure_torus_fourier_theta_series n)

def is_admissible_sub (J : Fin n → ℝ) : Prop :=
  J ∈ to_onnf_abbrev D.L D.w ℝ 0 ∧
  (∀ x ∈ to_onnf_abbrev D.L D.w ℝ 0, (ad D.L ℝ J ^ 3) *ᵥ x = -(ad D.L ℝ J *ᵥ x) ∧ (x ≠ 0 → x ⬝ᵥ transpose_relation D.L ℝ *ᵥ bounded_of_le ℝ D.w = 0 →
    x ⬝ᵥ (transpose_relation D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ to_onnf_abbrev D.L D.w ℝ 1, ((4 : ℝ) • ad D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ to_onnf_abbrev D.L D.w ℝ 2, ad D.L ℝ J *ᵥ s = 0

def special_mu_set : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, is_admissible_sub D J ∧ v ∈ to_onnf_abbrev D.L D.w ℝ 1 ∧ s ∈ to_onnf_abbrev D.L D.w ℂ 2 ∧
    μ = ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def affine_set : Set (Fin n → ℂ) := connectedComponentIn (special_mu_set D) μ₀

def good_dim : ℕ := n - (ad D.L ℂ μ₀ + 1).rank

abbrev period_domain_seminorm_axiom_bundle := Fin n → Fin (good_dim D μ₀) → ℂ

def matrix_factorization_of_submodule (μ : Fin n → ℂ) (B : period_domain_seminorm_axiom_bundle D μ₀) : Prop :=
  μ ∈ affine_set D μ₀ ∧ (ad D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧ (Matrix.of B).rank = good_dim D μ₀

def preserves_structure (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * ad D.L ℝ x = ad D.L ℝ (a *ᵥ x) * a) ∧ (∀ s ∈ to_onnf_abbrev D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' affine_set D μ₀ = affine_set D μ₀

def galois_scheme_definitions (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, preserves_structure D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, preserves_structure D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure modular_form_structure (k : ℕ) (χ : Fin n → ℚ) (f : period_domain_seminorm_axiom_bundle D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, matrix_factorization_of_submodule D μ₀ μ B}
  wt : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → ∀ g : Matrix (Fin (good_dim D μ₀)) (Fin (good_dim D μ₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ to_onnf_abbrev D.L D.w ℂ 2, ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = theta_series_lie_algebra.exp_decay_factor (bounded_of_le ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → ∃ C : ℝ, ∀ a, preserves_structure D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def eval_family_on_support : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → period_domain_seminorm_axiom_bundle D μ₀ → ℂ),
    (∀ χ ∈ s, modular_form_structure D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, matrix_factorization_of_submodule D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def Eqv (μ μ' : Fin n → ℂ) : Prop := ∃ γ ∈ Γ, ∃ s ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (Fin n → ℚ)),
  μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad D.L ℂ s)) *ᵥ μ

def h_omega_set (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ affine_set D μ₀ | μ ∈ theta_series_lie_algebra.span_rational_set ℂ (U : Set (Fin n → ℚ))}

def schneider_transcendence_height (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (h_omega_set D μ₀ U).Nonempty ∧ S = theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) (h_omega_set D μ₀ U)

def main_subgroup_property : Prop :=
  ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ special_mu_set D → galois_scheme_definitions D μ₀ Γ →
    theta_series_lie_algebra.small_leading_coefficient (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) (schneider_transcendence_height D μ₀ Γ) (Eqv D Γ) (good_dim D μ₀ - Module.finrank ℚ D.u)

end automorphic_transfer_framework
