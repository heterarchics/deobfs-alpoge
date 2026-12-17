module
public import Proofs.liouville_height_bounds
public import Proofs.special_polynomial_evaluation

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open MvPolynomial fin_embedding_partition_and_solution_construction special_polynomials_evaluation bounded_height_framework.V.homogeneous_aeval_and_localization

namespace derivation_eigenvalue_evaluation
variable {t : ℕ}

theorem factor_out_exact_order (D : Derivation ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization t) (mv_poly_fraction_ring_homogeneous_aeval_and_localization t))
    (hD : ∀ a, (triple_from_pair ℚ t).gen_element_of_index_schanuel_main_existence a 0 (evaluation_vector_special_polynomials_evaluation t) D ∈ (algebraMap ℚ (mv_poly_fraction_ring_homogeneous_aeval_and_localization t)).range)
    (l : Fin (t + t + 1)) : ∃ q : ℚ, D (evaluation_vector_special_polynomials_evaluation t l) = algebraMap ℚ _ q * evaluation_vector_special_polynomials_evaluation t l := by
  have complex_sign_to_zmod2 : ∀ a, ∃ c : ℚ, D (variable_as_unit t a : mv_poly_fraction_ring_homogeneous_aeval_and_localization t) = algebraMap ℚ _ c * variable_as_unit t a := by
    intro a
    obtain ⟨c, hc⟩ := hD a
    rw [evaluation_vector_special_polynomials_evaluation, derivation_on_solution] at hc
    refine ⟨c, ?_⟩
    rw [hc, mul_comm _ (D _), mul_assoc, inv_mul_cancel₀ (variable_as_unit t a).ne_zero, mul_one]
  rcases fin_trichotomy_partition l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨0, by simp [evaluation_vector_special_polynomials_evaluation]⟩
  · obtain ⟨c, hc⟩ := complex_sign_to_zmod2 a
    exact ⟨c, by simpa only [evaluation_vector_special_polynomials_evaluation, cons_one_append_at_upper] using hc⟩
  · obtain ⟨c, hc⟩ := complex_sign_to_zmod2 a
    refine ⟨-c, ?_⟩
    have h0 := (variable_as_unit t a).ne_zero
    simp only [evaluation_vector_special_polynomials_evaluation, w_of_eq_inv]
    rw [Derivation.leibniz_inv, hc, smul_eq_mul, map_neg]
    field_simp

theorem elements_nonzero (l : Fin (t + t + 1)) : evaluation_vector_special_polynomials_evaluation t l ≠ 0 := by
  rcases fin_trichotomy_partition l with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [evaluation_vector_special_polynomials_evaluation, (variable_as_unit t _).ne_zero]

end derivation_eigenvalue_evaluation

open derivation_eigenvalue_evaluation in
theorem integrality_property_evaluation_vector (t : ℕ) : (triple_from_pair ℚ t).derivation_ratio_condition 0 (evaluation_vector_special_polynomials_evaluation t) := by
  intro D hD b l
  obtain ⟨p, hp⟩ := factor_out_exact_order D hD l
  obtain ⟨q, hq⟩ := factor_out_exact_order D hD b
  have hb := elements_nonzero (t := t) b
  have key : D (evaluation_vector_special_polynomials_evaluation t l / evaluation_vector_special_polynomials_evaluation t b) =
      algebraMap ℚ _ (p - q) * (evaluation_vector_special_polynomials_evaluation t l / evaluation_vector_special_polynomials_evaluation t b) := by
    rw [Derivation.leibniz_div, hp, hq, map_sub]
    simp only [smul_eq_mul]
    field_simp
  rw [key]
  exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨l, rfl⟩)

end valuation_height_bounds_4.derivation_height_main
