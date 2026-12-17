module

public import Proofs.gaussian_theta_continuity

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix

def automorphic_form_convergence_condition : Prop :=
  ∀ g N : ℕ, 2 ≤ N → ∃ K : ℕ, 0 < K ∧ ∀ M : ℕ, 0 < M → K ∣ M → N ∣ M →
    ∀ γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ, γ ∈ symplecticGroup (Fin g) ℤ →
      congruent_identity_mod_n (M * N) γ →
      ∃ (ε : derivation_rank_kernel_structure g M → ℂ) (A : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ)
        (h : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) → ℂ),
        (∀ c c', congruent_mod_M_over_N M N c c' → ε c = ε c') ∧ ContinuousOn A {τ | symmetric_positive_definite_complex_matrix τ} ∧
        ContinuousOn h {x | symmetric_positive_definite_complex_matrix x.1} ∧
        ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ z, h (τ, z) ≠ 0 ∧
          ∀ c, theta_series_with_shift_gaussian_theta_transformations_3 M (numerator_block γ τ) (A τ *ᵥ z) c =
            h (τ, z) * ε c * theta_series_with_shift_gaussian_theta_transformations_3 M τ z c

def theta_modular_implication_chain : Prop :=
  theta_modular_transformation_gaussian_theta_transformations_3 → theta_equivalence_periodic → existence_differentiable_theta_correspondence → continuous_theta_map_quasi_periodicity →
    periodic_differentiable_is_affine → theta_proportional_implies_lattice_shift → affine_theta_implies_symplectic →
    automorphic_form_convergence_condition → theta_constant_nonvanishing_reduction → approximation_near_reference_property

end bounded_height_framework_2.gaussian_theta_transformations
