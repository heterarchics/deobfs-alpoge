module
public import Proofs.field_element_sum_def
public import Proofs.field_isometry_surjection
public import Proofs.galois_ideal_short_vector
public import Proofs.convex_cone_partial_sums
public import Proofs.independent_uniform_measure
public import Proofs.entropy_step_convolution

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : masking_structure L)

open Classical in
theorem error_bound_for_injective_evaluation {supported_by_K_only : ℝ} {m0 : ℕ} (hL : entropy_admissibility h supported_by_K_only m0) (ν : h.geometric_data) {P₁ P₂ : Finset (transcendental_witness L)}
    (hdisj : Disjoint P₁ P₂) (hsupp : ν.supp = P₁ ∪ P₂) {pure_shimura_bounds_composite_structure y₁ f₁ : h.W.M.F} {δ R₁ m : ℝ} (hδ : 0 < δ)
    (h_iterated_derivations : δ ≤ R₁) (element_of_S_j : h.finite_step_range_condition pure_shimura_bounds_composite_structure) (successor_x : h.finite_step_range_condition y₁) (d_dx2 : h.finite_step_range_condition f₁) (partial_sum_mul_element : h.finite_step_range_condition (pure_shimura_bounds_composite_structure ⊞₂ y₁))
    (nonconstant_ideal : step_function_is_staircase pure_shimura_bounds_composite_structure δ R₁) (my : step_function_is_staircase y₁ δ R₁) (auxiliary_complex_matrix_G_result : step_function_is_staircase f₁ δ R₁) (mp : step_function_is_staircase (pure_shimura_bounds_composite_structure ⊞₂ y₁) δ R₁)
    (hE : h.conductor_sum pure_shimura_bounds_composite_structure - m ≤ h.conductor_sum ((pure_shimura_bounds_composite_structure ⊞₂ y₁) ⊞₂ f₁)) :
    0 ≤ m + 2 * (supported_by_K_only * R₁ * Real.log (2 * R₁ / δ)) - combine_integrals ν pure_shimura_bounds_composite_structure + h.corrected_integral_def ν y₁ +
      ∑ p ∈ P₁, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b (pure_shimura_bounds_composite_structure ⊞₂ y₁) (ν.n p) +
      (h.conductor_sum f₁ - ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b f₁ (ν.n p)) +
      ∑ p ∈ P₂, h.normalized_log_norm_field_ext_galois_submodule p * (h.valuation_subring_from_prime_ideal_valuation_galois_descent p).b ((pure_shimura_bounds_composite_structure ⊞₂ y₁) ⊞₂ f₁) (ν.n p) := by
  classical
  have h1 := hL.box pure_shimura_bounds_composite_structure y₁ δ R₁ hδ h_iterated_derivations element_of_S_j successor_x nonconstant_ideal my ν ∅ (by simp)
  have h2 := hL.box (pure_shimura_bounds_composite_structure ⊞₂ y₁) f₁ δ R₁ hδ h_iterated_derivations partial_sum_mul_element d_dx2 mp auxiliary_complex_matrix_G_result
    (⟨P₂, ν.n, ν.atom_2⟩ : h.geometric_data) ∅ (by simp)
  simp only [Finset.sum_empty, add_zero] at h1 h2
  simp only [masking_structure.corrected_integral_def, combine_integrals, hsupp, Finset.sum_union hdisj] at h1 h2 ⊢
  linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
