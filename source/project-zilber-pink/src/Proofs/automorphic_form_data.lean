import Proofs.symplectic_modular_forms
import Proofs.irreducible_component_dim

set_option autoImplicit false
noncomputable section
namespace automorphic_forms
open Matrix Complex automorphic_forms.sl2_triple_structure_analytic_structural_axioms
open matrix_quadratic_form_bounds (triplet_structure matrix_over multiplicative_submultiplicative multiplicative_action_instance den is_eigenvalue_condition real_span_of_rational_set h_omega_set)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def theta_image_set {A G : Type} [Group G] (a : G → A → A) (Γ : Subgroup G) (W : Set A) : Set A :=
  {τ | ∃ γ ∈ Γ, ∃ τ' ∈ W, τ = a γ τ'}

variable {g : ℕ}

def smooth_decay_condition (D : Set (triplet_structure g)) (f : triplet_structure g → ℂ) : Prop :=
  DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ D}

def seminorm_structure (𝔥 : LieSubalgebra ℚ (matrix_over g ℚ)) (u : matrix_over g ℝ) : Prop :=
  ∀ A ∈ 𝔥, ∃ B ∈ 𝔥, u * A.map (Rat.cast : ℚ → ℝ) = B.map (Rat.cast : ℚ → ℝ) * u

section
variable (𝔥 : LieSubalgebra ℚ (matrix_over g ℚ)) {G : Type} [Group G] (a : G → triplet_structure g → triplet_structure g) (j : G → triplet_structure g → ℂ) (w : ℕ)

def structure_lt_m (γ : G) (δ : multiplicative_submultiplicative g) : Prop := ∀ τ ∈ h_omega_set 𝔥, a γ τ = multiplicative_action_instance δ.1 τ ∧ j γ τ = (den δ.1 τ).det ^ w

structure theta_structure_torus_fourier_theta_series : Prop where
  sp : ∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0
  ne : (h_omega_set 𝔥).Nonempty
  pos : 0 < w
  mul : ∀ τ ∈ h_omega_set 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ h_omega_set 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  jet_implies : ∀ γ, smooth_decay_condition (h_omega_set 𝔥) (j γ) ∧ ∀ p q, smooth_decay_condition (h_omega_set 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : matrix_over g ℝ →ₗ[ℝ] matrix_over g ℝ),
    (∀ A : 𝔥, ψ (A.1.map (Rat.cast : ℚ → ℝ)) = (φ A).1.map (Rat.cast : ℚ → ℝ)) ∧
      ∀ τ ∈ h_omega_set 𝔥, ∀ Y, is_eigenvalue_condition τ Y → is_eigenvalue_condition (a γ τ) (ψ Y)
  teichm_ller_lift : ∀ γ, ∀ τ ∈ h_omega_set 𝔥, ‖j γ τ‖ ^ 2 * ((a γ τ).map im).det ^ w = (τ.map im).det ^ w
  arith : ∃ (G₀ : Subgroup G) (N : ℕ), G₀.Normal ∧ G₀.FiniteIndex ∧ 0 < N ∧ (∀ γ ∈ G₀, ∃ δ, structure_lt_m 𝔥 a j w γ δ) ∧
    ∀ δ : multiplicative_submultiplicative g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → seminorm_structure 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) → ∃ γ ∈ G₀, structure_lt_m 𝔥 a j w γ δ

structure modular_form_structure (Γ : Subgroup G) (k : ℕ) (f : triplet_structure g → ℂ) : Prop where
  holo : smooth_decay_condition (h_omega_set 𝔥) f
  inv : ∀ γ ∈ Γ, ∀ τ ∈ h_omega_set 𝔥, f (a γ τ) = j γ τ ^ k * f τ
  grow_function : ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ h_omega_set 𝔥, ∀ Y, is_eigenvalue_condition τ Y →
    ‖f τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C * (1 + (Yᵀ * Y).trace) ^ n

def eval_family_on_support (Γ : Subgroup G) : Set (triplet_structure g → ℂ) := {f | ∃ k, modular_form_structure 𝔥 a j w Γ k f}

def schneider_transcendence_height (Γ : Subgroup G) (S : Set (triplet_structure g)) : Prop := ∃ 𝔨 ≤ 𝔥, (h_omega_set 𝔨).Nonempty ∧ S = theta_image_set a Γ (h_omega_set 𝔨)

end

def field_galois_approximation : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (matrix_over g ℚ)) (G : Type) [Group G] (a : G → triplet_structure g → triplet_structure g)
  (j : G → triplet_structure g → ℂ) (w : ℕ), theta_structure_torus_fourier_theta_series 𝔥 a j w → ∀ τ ∈ h_omega_set 𝔥, ∀ Y, is_eigenvalue_condition τ Y →
    small_leading_coefficient (h_omega_set 𝔥) (eval_family_on_support 𝔥 a j w ⊤) (schneider_transcendence_height 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p)
      (Module.finrank ℝ ↥(real_span_of_rational_set (𝔥 : Set (matrix_over g ℚ)) ⊓
        LinearMap.ker (LinearMap.mulLeft ℝ Y + LinearMap.mulRight ℝ Y)) / 2)

def lower_left_block_action (u : matrix_over g ℝ) (τ : triplet_structure g) : triplet_structure g := (u.map ofReal).toBlocks₂₁ * τ + (u.map ofReal).toBlocks₂₂
def extend_y_to_sum_type (u : matrix_over g ℝ) (τ : triplet_structure g) : triplet_structure g := ((u.map ofReal).toBlocks₁₁ * τ + (u.map ofReal).toBlocks₁₂) * (lower_left_block_action u τ)⁻¹

def main_hypothesis_part_two : Prop := ∀ (g : ℕ) (𝔥 : LieSubalgebra ℚ (matrix_over g ℚ)) (Γ : Subgroup (symplecticGroup (Fin g) ℝ)),
  (∀ A ∈ 𝔥, Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0) → (h_omega_set 𝔥).Nonempty → (∀ u ∈ Γ, seminorm_structure 𝔥 u.1) →
  (∃ F : Finset Γ, ∀ u : Γ, ∃ v ∈ F, ∃ δ : multiplicative_submultiplicative g, (u * v⁻¹).1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  (∃ N : ℕ, 0 < N ∧ ∀ δ : multiplicative_submultiplicative g, (∀ p q, (N : ℤ) ∣ (δ.1 - 1) p q) → seminorm_structure 𝔥 (δ.1.map (Int.cast : ℤ → ℝ)) →
    ∃ u : Γ, u.1.1 = δ.1.map (Int.cast : ℤ → ℝ)) →
  theta_structure_torus_fourier_theta_series 𝔥 (fun u : Γ => extend_y_to_sum_type u.1.1) (fun u τ => (lower_left_block_action u.1.1 τ).det) 1

def main_subgroup_property : Prop := field_galois_approximation ∧ main_hypothesis_part_two

end automorphic_forms
