module
public import Proofs.localized_matrix_ring

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

def root_of_unity_exponential (M : ℕ) : ℂ := exp (2 * Real.pi * I / (8 * M ^ 2))

def generated_subalgebra_closure (g M : ℕ) : Subalgebra ℚ (localized_ring_gaussian_theta_transformations g) :=
  sInf {S | algebraMap ℂ (localized_ring_gaussian_theta_transformations g) (root_of_unity_exponential M) ∈ S ∧ (∀ c, theta_series_with_characteristic M c ∈ S) ∧ (∀ E, frame_determinant_element M E ∈ S) ∧
    ∀ F ∈ S, ∀ (f : Frame g M) (i : extended_domain_as_option g),
      residue_integral_transform (Function.update (fun s => theta_series_with_characteristic M (f s)) i F) ∈ S}

def same_parity_mod_two {M : ℕ} (a b : derivation_rank_kernel_structure g M) : Prop :=
  ∀ j, (a.1 j : ℕ) % 2 = (b.1 j : ℕ) % 2 ∧ (a.2 j : ℕ) % 2 = (b.2 j : ℕ) % 2

structure automorphism_data_structure (g M : ℕ) where
  map : (extended_domain_as_option g → ℂ) → extended_domain_as_option g → ℂ
  contDiffOn : ContDiffOn ℂ ∞ map (invertible_matrix_opens g)
  mapsTo : Set.MapsTo map (invertible_matrix_opens g) (invertible_matrix_opens g)
  surjOn : Set.SurjOn map (invertible_matrix_opens g) (invertible_matrix_opens g)
  act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ
  factor : Matrix (Fin g) (Fin g) ℂ → ℂ
  matrix_commutes : ∀ x : invertible_matrix_opens g, matrix_from_extended_function (map x) = act (matrix_from_extended_function x.1)
  map_none : ∀ x : invertible_matrix_opens g, map x none = x.1 none * factor (matrix_from_extended_function x.1)
  scalar_nonzero_from_nonzero_component : ∀ τ, symmetric_positive_definite_complex_matrix τ → factor τ ≠ 0
  perm : Equiv.Perm (derivation_rank_kernel_structure g M)
  rank_kernel_perm : Equiv.Perm (derivation_rank_kernel_structure g 2)
  exponent : derivation_rank_kernel_structure g M → ℕ
  n_degree : ℕ
  degree_3 : ℕ
  perm_preserves_quadrant : ∀ a s, quadrant_condition a s → quadrant_condition (perm a) (rank_kernel_perm s)
  perm_preserves_parity : ∀ a b, same_parity_mod_two a b → same_parity_mod_two (perm a) (perm b)
  gaussian_sum_scaling : ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ a,
    theta_series_zero_linear_term M τ a = root_of_unity_exponential M ^ exponent a * factor τ * theta_series_zero_linear_term M (act τ) (perm a)
  determinant_factorization_via_embedding : ∀ τ, symmetric_positive_definite_complex_matrix τ → ∀ E : Fin g → derivation_rank_kernel_structure g M,
    determinant_of_column_matrix M τ E = root_of_unity_exponential M ^ (degree_3 + ∑ i, exponent (E i)) * factor τ ^ (g + 2) *
      determinant_of_column_matrix M (act τ) (perm ∘ E)
  det_fderiv_eq : ∀ x : invertible_matrix_opens g, LinearMap.det (fderiv ℂ map x : (extended_domain_as_option g → ℂ) →ₗ[ℂ] extended_domain_as_option g → ℂ) =
    root_of_unity_exponential M ^ n_degree * factor (matrix_from_extended_function x.1) ^ (2 * g + 3)

def automorphism_data_structure.comap_alg_hom {M : ℕ} (Γ : automorphism_data_structure g M) : localized_ring_gaussian_theta_transformations g →ₐ[ℂ] localized_ring_gaussian_theta_transformations g :=
  smooth_function_subalgebra_ring_localization_derivation.comap_alg_hom Γ.map Γ.contDiffOn Γ.mapsTo

def uniform_density_condition (g M : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∃ Γ : automorphism_data_structure g M, positive_definite_imaginary_bound c (Γ.act τ)

def global_uniform_bound_gaussian_theta_transformations : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → uniform_density_condition g M c

end bounded_height_framework_2.gaussian_theta_transformations
