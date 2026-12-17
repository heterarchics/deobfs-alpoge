import Proofs.nondegenerate_polynomial_bound

noncomputable section

open MvPolynomial Filter Topology
open scoped InnerProductSpace

namespace derivation_frame_existence

abbrev hermitian_complex_structure (n : ℕ) : Type := MvPolynomial (Fin n) ℂ

variable {n : ℕ}

def periodicity_data (d : ℕ) (F : hermitian_complex_structure n) : Prop := F.IsHomogeneous d ∧ nondegenerate_polynomial F

def base_to_add_hom (F : hermitian_complex_structure n) : Submodule ℂ (hermitian_complex_structure n) :=
  Submodule.span ℂ (Set.range fun q : Fin n × Fin n => X q.1 * pderiv q.2 F)

def derivation_frame_structure (d : ℕ) (Φ : ℂ → hermitian_complex_structure n) (t₀ : ℂ) : Prop :=
  (∀ α, AnalyticAt ℂ (fun t => (Φ t).coeff α) t₀) ∧ ∀ᶠ t in 𝓝 t₀, (Φ t).IsHomogeneous d

def coefficientwise_derivative (Φ : ℂ → hermitian_complex_structure n) (ξ : hermitian_complex_structure n) (t₀ : ℂ) : Prop :=
  ∀ α, HasDerivAt (fun t => (Φ t).coeff α) (ξ.coeff α) t₀

def limit_of_homogeneous_family {T : Type} (d : ℕ) (l : Filter T) (Φ : T → hermitian_complex_structure n) (F : hermitian_complex_structure n) : Prop :=
  F.IsHomogeneous d ∧ (∀ᶠ t in l, (Φ t).IsHomogeneous d) ∧ ∀ α, Tendsto (fun t => (Φ t).coeff α) l (𝓝 (F.coeff α))

def gram_determinant_derivation_frame_existence {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (v : Fin p → V) : ℝ :=
  (Matrix.gram ℂ v).det.re

def local_lower_bound_via_analytic (Ψ : ℂ → ℝ) (t₀ : ℂ) (κ : ℝ) : Prop := ∃ (g : ℂ → ℂ) (C : ℝ), AnalyticAt ℂ g t₀ ∧
  Real.exp (g t₀).re = Ψ t₀ ∧ ∀ᶠ t in 𝓝 t₀, Real.exp ((g t).re + κ * ‖t - t₀‖ ^ 2 - C * ‖t - t₀‖ ^ 3) ≤ Ψ t

structure admissible_form_structure (d r : ℕ) (c : ℝ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop where
  pos : 0 < c
  ker : ∀ F ξ, periodicity_data d F → ξ.IsHomogeneous d → (θ F ξ = 0 ↔ ξ ∈ base_to_add_hom F)
  cont : ∀ (T : Type) (l : Filter T) (Φ ξ index_map_x : T → hermitian_complex_structure n) (F η η' : hermitian_complex_structure n), nondegenerate_polynomial F → limit_of_homogeneous_family d l Φ F →
    limit_of_homogeneous_family d l ξ η → limit_of_homogeneous_family d l index_map_x η' → Tendsto (fun t => ⟪θ (Φ t) (ξ t), θ (Φ t) (index_map_x t)⟫_ℂ) l (𝓝 ⟪θ F η, θ F η'⟫_ℂ)
  support : ∀ (p : ℕ) (Φ : ℂ → hermitian_complex_structure n) (ξ : Fin p → ℂ → hermitian_complex_structure n) (η : hermitian_complex_structure n) (t₀ : ℂ), derivation_frame_structure d Φ t₀ →
    nondegenerate_polynomial (Φ t₀) → (∀ a, derivation_frame_structure d (ξ a) t₀) → coefficientwise_derivative Φ η t₀ →
    0 < gram_determinant_derivation_frame_existence (fun a => θ (Φ t₀) (ξ a t₀)) →
      local_lower_bound_via_analytic (fun t => gram_determinant_derivation_frame_existence fun a => θ (Φ t) (ξ a t)) t₀ 0 ∧
      (θ (Φ t₀) η ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        local_lower_bound_via_analytic (fun t => gram_determinant_derivation_frame_existence fun a => θ (Φ t) (ξ a t)) t₀ (c * ‖θ (Φ t₀) η‖ ^ 2))

structure theta_structure_extended (d r : ℕ) (c : ℝ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)) : Prop
    extends admissible_form_structure d r c θ where
  differentiable_function_lipschitz_bound : ∀ (Φ : ℂ → hermitian_complex_structure n) (η : hermitian_complex_structure n) (t₀ t : ℂ) (R : ℝ),
    (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball t₀ R)) → (∀ s ∈ Metric.ball t₀ R, periodicity_data d (Φ s)) →
    t ∈ Metric.ball t₀ R → coefficientwise_derivative Φ η t → c * ‖θ (Φ t) η‖ ^ 2 ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2
  invariant : ∀ (F ξ index_map_x : hermitian_complex_structure n) (g : GL (Fin n) ℂ), periodicity_data d F → ξ.IsHomogeneous d → index_map_x.IsHomogeneous d →
    ⟪θ (subst g.val F) (subst g.val ξ), θ (subst g.val F) (subst g.val index_map_x)⟫_ℂ = ⟪θ F ξ, θ F index_map_x⟫_ℂ

def height_bounds_and_homogenization : Prop := ∀ n d : ℕ, 2 ≤ d → ∃ (r : ℕ) (c : ℝ) (θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)),
  theta_structure_extended d r c θ

end derivation_frame_existence
