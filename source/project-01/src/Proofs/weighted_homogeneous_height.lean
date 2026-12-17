module
public import Proofs.nonvanishing_height_scheme

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.weighted_homogeneous_main_theorem
open MvPolynomial bounded_height_framework_2.V.primcodable_structure NumberField Height Module

def weighted_homogeneous_log_height_bound_weighted_homogeneous_main_theorem_3 : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι κ : Type) [Fintype ι] [Fintype κ]
  (s m : ℕ) (ζ : K) (x : ι → K) (R : κ → MvPolynomial (Option ι) ℤ), 0 < m → ζ ^ m = 1 →
  (∀ q, bounded_height_number_field_conditions s (R q) ∧ (R q).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) →
  logHeight (fun q => aeval (fun o : Option ι => o.elim ζ x) (R q)) ≤ 3 * logHeight x + s * finrank ℚ K

def homogeneous_derivative_vanishing : Prop := ∀ (g M s : ℕ) (R : derivation_rank_kernel_structure g M → even_indexed_pair_type g M →
    even_indexed_pair_type g M → derivation_rank_kernel_structure g M → MvPolynomial (Option (derivation_rank_kernel_structure g M)) ℤ),
  weighted_homogeneous_identity s R → ∀ τ : Matrix (Fin g) (Fin g) ℂ, symmetric_positive_definite_complex_matrix τ → ∀ E₀ : Fin g → even_indexed_pair_type g M,
  determinant_of_column_matrix M τ (Subtype.val ∘ E₀) ≠ 0 → ∀ (a : derivation_rank_kernel_structure g M) (κ μ : ℂ)
  (B : Matrix (Fin g) (Fin g) ℂ), κ * theta_series_zero_linear_term M τ a ≠ 0 → B.IsSymm →
  (∀ e e', ∑ c, aeval (fun o : Option (derivation_rank_kernel_structure g M) => o.elim (root_of_unity_exponential M) fun b =>
      κ * theta_series_zero_linear_term M τ b) (R a e e' c) *
    (μ * (κ * theta_series_zero_linear_term M τ c) + ∑ j, ∑ k, B j k * rational_point_lattice_term {j, k} M τ 0 c) = 0) → B = 0

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.weighted_homogeneous_main_theorem
