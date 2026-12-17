import Proofs.irreducible_component_dim

set_option autoImplicit false
noncomputable section
namespace automorphic_forms.sl2_triple_structure_analytic_structural_axioms
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (X : Set (Fin m → ℂ)) (Γ : Subgroup (GL (Fin m) ℤ))

def bilinear_deriv_lift (z w : Fin m → ℂ) : ℂ := z ⬝ᵥ Q.map (Int.cast : ℤ → ℂ) *ᵥ w

def signature_condition : Prop := ∃ (P : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ), P.det ≠ 0 ∧
  Pᵀ * Q.map (Int.cast : ℤ → ℚ) * P = diagonal d ∧ ∀ i, if i.1 < 2 then d i < 0 else 0 < d i

def span_membership_set : Set (Fin m → ℂ) := {z | bilinear_deriv_lift Q z z = 0 ∧ (bilinear_deriv_lift Q z (star z)).re < 0}

def map_submodule_by_linear (γ : GL (Fin m) ℤ) (z : Fin m → ℂ) : Fin m → ℂ := γ.1.map (Int.cast : ℤ → ℂ) *ᵥ z

def preserves_Q_and_set (γ : GL (Fin m) ℤ) : Prop := γ.1ᵀ * Q * γ.1 = Q ∧ map_submodule_by_linear γ '' X = X

def galois_scheme_definitions : Prop :=
  (∀ γ ∈ Γ, preserves_Q_and_set Q X γ) ∧ ∃ F : Finset (GL (Fin m) ℤ), ∀ γ, preserves_Q_and_set Q X γ → ∃ γ' ∈ F, γ'⁻¹ * γ ∈ Γ

def bilinear_bound_holds : Prop :=
  (∀ γ ∈ Γ, preserves_Q_and_set Q X γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ, preserves_Q_and_set Q X γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

structure modular_form_structure (k : ℕ) (F : (Fin m → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ F X
  hom : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X, t ^ k * F (t • z) = F z
  inv : ∀ γ ∈ Γ, ∀ z ∈ X, F (map_submodule_by_linear γ z) = F z
  function_growth_bounds : ∃ (C : ℝ) (N : ℕ), ∀ z ∈ X, bilinear_deriv_lift Q z (star z) = -1 → ‖F z‖ ≤ C * ‖z‖ ^ N

def eval_family_on_support : Set ((Fin m → ℂ) → ℂ) := {F | ∃ k, modular_form_structure Q X Γ k F}

def is_eigenvector_with_kernel_condition (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.map ofReal *ᵥ z = I • z ∧ ∀ v : Fin m → ℝ, bilinear_deriv_lift Q z (fun i => v i) = 0 → A *ᵥ v = 0

def h_omega_set (𝔨 : LieSubalgebra ℚ (Matrix (Fin m) (Fin m) ℚ)) : Set (Fin m → ℂ) :=
  {z ∈ X | ∃ A ∈ Submodule.span ℝ ((fun A : Matrix (Fin m) (Fin m) ℚ => A.map (Rat.cast : ℚ → ℝ)) ''
    (𝔨 : Set (Matrix (Fin m) (Fin m) ℚ))), is_eigenvector_with_kernel_condition Q z A}

def Eqv (z z' : Fin m → ℂ) : Prop := ∃ γ ∈ Γ, ∃ t : ℂ, t ≠ 0 ∧ z' = t • map_submodule_by_linear γ z

def schneider_transcendence_height (S : Set (Fin m → ℂ)) : Prop :=
  ∃ 𝔨, (h_omega_set Q X 𝔨).Nonempty ∧ S = relation_image_theta_series_lie_algebra (Eqv Γ) (h_omega_set Q X 𝔨)

def main_subgroup_property : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), signature_condition Q → ∀ z₀ ∈ span_membership_set Q, ∀ X, X = connectedComponentIn (span_membership_set Q) z₀ →
    ∀ Γ, galois_scheme_definitions Q X Γ → small_leading_coefficient X (eval_family_on_support Q X Γ) (schneider_transcendence_height Q X Γ) (Eqv Γ) n

def main_conjecture_irreducible_component_dimension_2_3 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), signature_condition Q → ∀ z₀ ∈ span_membership_set Q, ∀ X, X = connectedComponentIn (span_membership_set Q) z₀ →
    ∀ Γ, bilinear_bound_holds Q X Γ → small_leading_coefficient X (eval_family_on_support Q X Γ) (schneider_transcendence_height Q X Γ) (Eqv Γ) n

end automorphic_forms.sl2_triple_structure_analytic_structural_axioms
