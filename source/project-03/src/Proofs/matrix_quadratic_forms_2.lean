import Proofs.empty_module_23
import Proofs.lattice_theta_classification
import Proofs.theta_series_isogeny

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix bounded_height_framework.gaussian_theta_transformations MvPolynomial

def multi_level_vanishing (g M : ℕ) : Prop := ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_imag τ →
  ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : derivation_rank_kernel_structure g M → L),
    proportional_to_embedding i (theta_series_zero_linear_term M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      Ideal.map (map i) (extended_vanishing_ideal L i τ M) = extended_vanishing_ideal ℂ (RingHom.id ℂ) τ M ∧
      ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : derivation_rank_kernel_structure g M ≃ derivation_rank_kernel_structure g M)
        (ε : derivation_rank_kernel_structure g M → ℂ) (κ : ℂ), symmetric_positive_definite_imag τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
          extended_vanishing_ideal L i τ M = evaluation_ideal_gaussian_theta_transformations_4 L s τ' M σ ε ∧
          (fun c => ε c * theta_series_zero_linear_term M τ' (σ c)) = κ • (s ∘ y)

def conductivity_threshold (g : ℕ) : ℕ := def_factorial_power_bound g * bounding_constant_definition g

def main_conjecture_statement_matrix_quadratic_forms_4 : Prop := ∀ g M : ℕ, ∀ hM : 0 < M, conductivity_threshold g ∣ M → multi_level_vanishing g M ∧ range_membership_from_ae_constancy g M hM

variable {g : ℕ}

noncomputable def twisted_matrix_coefficient (M : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ℂ := ex (embed_real_to_complex_complex_exponential_fundamentals (scaled_lattice_vector_matrix_quadratic_forms_2 M l).1 ⬝ᵥ embed_real_to_complex_complex_exponential_fundamentals (scaled_lattice_vector_matrix_quadratic_forms_2 M l).2) * theta_series_term_matrix_quadratic_forms true Ω z (scaled_lattice_vector_matrix_quadratic_forms_2 M l) (.inl (.inl true))

noncomputable def evaluation_map_def (M n : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (c : derivation_rank_kernel_structure g M) : ℂ :=
  twisted_matrix_coefficient M Ω z (fun j => (c.1 j : ℕ), fun j => (n * c.2 j : ℕ))

end matrix_quadratic_forms
