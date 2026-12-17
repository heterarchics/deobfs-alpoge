module
public import Proofs.invariant_conjecture_locus
public import Proofs.symplectic_reduction_properties

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial

variable {g : ℕ}

def deformation_map_gaussian_theta_transformations (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ) :
    derivation_rank_kernel_structure g M ⊕ derivation_rank_kernel_structure g M → ℂ :=
  sum_elim_linear_map_gaussian_theta_transformations_3 M (tau_deformation_by_basis τ w.1) w.2.1 w.2.2.1 w.2.2.2

def local_analytic_isomorphism_statement : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (p : ι → ℂ), p ∈ zeroLocus ℂ P → eval p h ≠ 0 →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → Φ w₀ = p → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds p, zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        ∃ (d : ℕ) (𝒢 : coordinate_change_data ι d), 𝒢.good_frame_structure_algebraic_number_theory_minkowski P h ∧ eval (𝒢.coord_change_map p) 𝒢.field_sum_sq_bound ≠ 0

def deformation_smoothness_statement : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ → ∃ ε : ℝ, 0 < ε ∧
      (∀ t : upper_triangle_indices g → ℂ, ‖t‖ < ε → symmetric_positive_definite_complex_matrix (tau_deformation_by_basis τ t)) ∧
      ContDiffOn ℂ 1 (deformation_map_gaussian_theta_transformations M τ) (Metric.ball 0 ε ×ˢ Set.univ) ∧
      Function.Injective (fderiv ℂ (deformation_map_gaussian_theta_transformations M τ) (0, z₀, 1, 1))

def deformation_surjectivity_statement : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), symmetric_positive_definite_complex_matrix τ →
      (∃ c, theta_series_with_shift_gaussian_theta_transformations_3 M τ z₀ c ≠ 0) →
      ∀ U ∈ nhds ((0, z₀, 1, 1) : (upper_triangle_indices g → ℂ) × (Fin g → ℂ) × ℂ × ℂ),
        ∃ O ∈ nhds (theta_function_gaussian_theta_transformations_2 M τ z₀),
          zeroLocus ℂ (vanishing_ideal_gaussian_theta_transformations_2 g M) ∩ O ⊆ deformation_map_gaussian_theta_transformations M τ '' U

def analytic_to_ramification_implication : Prop :=
  frame_nonvanishing_property_gaussian_theta_transformations_2 → divisibility_nonvanishing_prop → local_smoothness_prop → deformation_smoothness_statement

def chain_of_implications_main_gaussian_theta_transformations : Prop :=
  nonvanishing_on_divisible_level → ideal_primality_conjecture → deformation_smoothness_statement → deformation_surjectivity_statement →
    local_analytic_isomorphism_statement → geometric_construction_conjecture

end bounded_height_framework_2.gaussian_theta_transformations
