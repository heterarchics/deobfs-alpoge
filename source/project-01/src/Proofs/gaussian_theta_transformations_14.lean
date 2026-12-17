module
public import Proofs.fraction_ring_theta_transformations
public import Proofs.derivation_localization_lift

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open MvPolynomial Complex bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3

variable {g : ℕ}

def cyclotomic_subalgebra_image (g M : ℕ) : Subalgebra ℚ (fraction_ring_of_integral_domain g) :=
  (generated_subalgebra_closure g M).map (IsScalarTower.toAlgHom ℚ (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))

def cyclotomic_subfield_closure (g M : ℕ) : Subfield (fraction_ring_of_integral_domain g) :=
  Subfield.closure (cyclotomic_subalgebra_image g M : Set (fraction_ring_of_integral_domain g))

def weighted_sum_element_gaussian_theta_transformations (M : ℕ) (n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ) : localized_ring_gaussian_theta_transformations g :=
  ∑ σ, (n σ : localized_ring_gaussian_theta_transformations g) * (product_over_parity_maps M σ).1

def taylor_coefficient_normalizer (t : extended_domain_as_option g) : fraction_ring_of_integral_domain g :=
  if t = none then
    algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
      (algebraMap ℂ (localized_ring_gaussian_theta_transformations g) ((2 * Real.pi * I) ^ Fintype.card (upper_triangle_indices g))⁻¹ * scalar_at_none g ^ (2 * g + 3))
  else 1

def scaled_partial_derivative_gaussian_theta_transformations (t : extended_domain_as_option g) : Derivation ℚ (fraction_ring_of_integral_domain g) (fraction_ring_of_integral_domain g) :=
  taylor_coefficient_normalizer t •
    Derivation.to_derivation_K (K := fraction_ring_of_integral_domain g)
      ((smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1)).restrictScalars ℚ :
        Derivation ℚ (localized_ring_gaussian_theta_transformations g) (localized_ring_gaussian_theta_transformations g))

theorem derivation_matrix_determinant_identity_gaussian_theta_transformations (F : extended_domain_as_option g → localized_ring_gaussian_theta_transformations g) :
    (Matrix.of fun a j : extended_domain_as_option g => scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (F j))).det =
      algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (residue_integral_transform F) := by
  have hentry : ∀ a j, scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (F j)) =
      taylor_coefficient_normalizer a * algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g)
        (smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single a 1) (F j)) := by
    intro a j
    rw [scaled_partial_derivative_gaussian_theta_transformations, Derivation.smul_apply, smul_eq_mul, Derivation.derivation_commutes_with_algebra_map_ring_localization_derivation]
    rfl
  have h_matrix_def : (Matrix.of fun a j : extended_domain_as_option g =>
      scaled_partial_derivative_gaussian_theta_transformations a (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g) (F j))) =
      Matrix.of fun a j => taylor_coefficient_normalizer a *
        Matrix.transpose ((Matrix.of fun s t : extended_domain_as_option g =>
          smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1) (F s)).map (algebraMap (localized_ring_gaussian_theta_transformations g) (fraction_ring_of_integral_domain g))) a j := by
    ext a j
    simp only [Matrix.of_apply, hentry, Matrix.transpose_apply, Matrix.map_apply]
  rw [h_matrix_def, Matrix.det_mul_column, Matrix.det_transpose, Fintype.prod_option]
  simp only [taylor_coefficient_normalizer, ↓reduceIte, Option.some_ne_none, Finset.prod_const_one, mul_one]
  rw [residue_integral_transform, Algebra.smul_def, ← mul_assoc, smooth_function_subalgebra_ring_localization_derivation.det_ratio_def, map_mul _ _ (Matrix.det _),
    RingHom.map_det, RingHom.mapMatrix_apply]

theorem weighted_sum_in_subalgebra (M : ℕ) (n : (derivation_rank_kernel_structure g 2 → derivation_rank_kernel_structure g M) → ℤ) :
    weighted_sum_element_gaussian_theta_transformations M n ∈ generated_subalgebra_closure g M := by
  refine Subalgebra.sum_mem _ fun σ _ => Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) ?_
  exact (product_over_parity_maps M σ).2

theorem subalgebra_subset_subfield (g M : ℕ) :
    (cyclotomic_subalgebra_image g M : Set (fraction_ring_of_integral_domain g)) ⊆ cyclotomic_subfield_closure g M :=
  Subfield.subset_closure

end bounded_height_framework_2.gaussian_theta_transformations
