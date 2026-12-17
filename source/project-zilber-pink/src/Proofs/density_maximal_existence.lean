import Proofs.special_eigenspace_defect

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework
open Matrix almost_complex_lattice_automorphic

variable {n : ℕ} (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def valuation_bound_main_theorem (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), ∃ μ₁ ∈ affine_set D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ bounded_of_le ℂ x ∈ theta_series_lie_algebra.span_rational_set ℂ (U : Set (Fin n → ℚ))) ∧
    S = theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) {μ ∈ affine_set D μ₀ | μ - μ₁ ∈ theta_series_lie_algebra.span_rational_set ℂ (U : Set (Fin n → ℚ))}

def image_set_under_morphism (μ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {μ' ∈ affine_set D μ₀ | ∃ (U : Submodule ℚ (Fin n → ℚ)) (φ : Matrix (Fin n) (Fin n) ℚ), D.u ≤ U ∧ μ ∈ h_omega_set D μ₀ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U ∧ φ *ᵥ ad D.L ℚ x *ᵥ y - ad D.L ℚ (φ *ᵥ x) *ᵥ φ *ᵥ y ∈ D.u) ∧
    (∀ s ∈ D.u, φ *ᵥ s ∈ D.u) ∧ μ' - φ.map (Rat.cast : ℚ → ℂ) *ᵥ μ ∈ theta_series_lie_algebra.span_rational_set ℂ (D.u : Set (Fin n → ℚ))}

def def_shifted_set_condition (a : Fin n → ℂ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ G : Submodule ℚ (Fin n ⊕ Fin n → ℚ),
    (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
    (∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G) ∧ S.Nonempty ∧
    S = theta_series_lie_algebra.relation_image_theta_series_lie_algebra (Eqv D Γ) {μ ∈ affine_set D μ₀ | Sum.elim a μ ∈ theta_series_lie_algebra.span_rational_set ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}

def def_main_conjecture : Prop :=
  ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ special_mu_set D → galois_scheme_definitions D μ₀ Γ → ∀ a ∈ affine_set D μ₀,
    theta_series_lie_algebra.small_leading_coefficient (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) (def_shifted_set_condition D μ₀ Γ a) (Eqv D Γ) (good_dim D μ₀ - Module.finrank ℚ D.u)

def def_maximal_existence : Prop :=
  ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ special_mu_set D → galois_scheme_definitions D μ₀ Γ →
    ∀ V, theta_series_lie_algebra.is_irreducible_component_irreducible_component_dimension_3 (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) V → {Q | Maximal (fun S => schneider_transcendence_height D μ₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, schneider_transcendence_height D μ₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => schneider_transcendence_height D μ₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

def def_density_implication : Prop :=
  ∀ (n : ℕ) (D : theta_structure_torus_fourier_theta_series n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ special_mu_set D → galois_scheme_definitions D μ₀ Γ →
    ∀ V μ, theta_series_lie_algebra.is_irreducible_component_irreducible_component_dimension_3 (affine_set D μ₀) (eval_family_on_support D μ₀ Γ) V →
      (∀ F ∈ eval_family_on_support D μ₀ Γ, (∀ p ∈ V ∩ image_set_under_morphism D μ₀ μ, F p = 0) → ∀ p ∈ V, F p = 0) → valuation_bound_main_theorem D μ₀ Γ V

end automorphic_transfer_framework
