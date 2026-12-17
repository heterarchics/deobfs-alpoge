module
public import Proofs.counting_bound_height
public import Proofs.linear_map_poly_coefficients

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
open Polynomial valuation_height_bounds_4.diophantine_counting_height_bounds.common_zeros_bound

theorem common_zeros_bound_instance : common_zeros_bound := by
  intro k _ _ n P H _ hP h_find_spec hH h_sum_bound_14 term_plrxrs
  classical
  obtain ⟨i, hi⟩ : ∃ i, H.coeff i ≠ 0 := by
    by_contra h
    push Not at h
    exact hH (Polynomial.ext fun i => by simp [h i])
  obtain ⟨j, hj⟩ : ∃ j, (H.coeff i).coeff j ≠ 0 := by
    by_contra h
    push Not at h
    exact hi (Polynomial.ext fun j => by simp [h j])
  obtain ⟨φ, hφ⟩ : ∃ φ : k →ₗ[ℚ] ℚ, φ ((H.coeff i).coeff j) ≠ 0 := by
    by_contra h
    push Not at h
    exact hj ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h)
  set G := apply_linear_map_to_bivariate_poly φ H with h_zero
  have h_min_spec : G ≠ 0 := fun h => hφ (by rw [← apply_linear_map_bivariate_coeff_spec, ← h_zero, h]; simp)
  have find_spec_prop : G.natDegree ≤ H.natDegree := apply_linear_map_natDegree_bound φ H
  have h_continuous_on_2 : ∀ i, (G.coeff i).natDegree ≤ n := fun i => (apply_linear_map_coeff_natDegree_bound φ H i).trans (term_plrxrs i)
  have hdvd : ¬ P ∣ G := fun h => by
    have := natDegree_le_of_dvd h h_min_spec
    omega
  have key := bounded_height_framework.divisor_bound_lattice_geometry.step_function_structure_matrix_step_filtration_foundations.bivariate_common_zero_main (2 * n) P G hP hdvd (bounded_bivariate_height_bound h_find_spec.1 h_find_spec.2)
    (bounded_bivariate_height_bound (by have := h_find_spec.1; omega) h_continuous_on_2)
  refine (Set.encard_le_encard ?_).trans (key.trans ?_)
  · rintro z ⟨coordinate_satisfies_H, hz2⟩
    refine ⟨coordinate_satisfies_H, ?_⟩
    simp only [h_zero, apply_linear_map_commutes_with_evalEval φ H term_plrxrs, hz2, map_zero]
  · norm_num
    ring_nf
    rfl

end valuation_height_bounds_4.diophantine_counting_height_bounds.number_field_p_adic_transfer
