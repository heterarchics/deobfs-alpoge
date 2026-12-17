import Proofs.witt_vector_approximation
import Proofs.hensel_lift_degree_bound
import Proofs.witt_vector_truncation_3

noncomputable section
namespace multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
open bounded_height_framework bounded_height_framework.V entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

private theorem lift_growth_lower_bound_height_bound_main_2 {a : ℕ} {G G' : ℕ → ℕ} (hG : field_lifting_and_implicit_function a G G') (g : ℕ) :
    6 * g + 6 ≤ G' g := by
  obtain ⟨⟨hmono, h_growth_axioms⟩, is_match_at⟩ := hG
  have h_poly_ineq : ∀ b, (b + 2) ^ 3 ≤ G b := fun b => by
    refine le_trans ?_ (h_growth_axioms b)
    have h3 : 3 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
    calc (b + 2) ^ 3 ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h3
  have hle : ∀ b, b ≤ G b := fun b =>
    (le_trans (by omega) (Nat.le_self_pow (by norm_num) (b + 2))).trans (h_poly_ineq b)
  have h_g_le_g_prime_2 : G^[1] g ≤ G^[9] g := hmono.monotone_iterate_of_le_map (hle g) (by norm_num)
  have coefficients_realizable_as_mvpolynomials : 6 * g + 6 ≤ (g + 2) ^ 3 := by
    ring_nf; nlinarith [Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
  calc 6 * g + 6 ≤ (g + 2) ^ 3 := coefficients_realizable_as_mvpolynomials
    _ ≤ G g := h_poly_ineq g
    _ = G^[1] g := rfl
    _ ≤ G^[9] g := h_g_le_g_prime_2
    _ ≤ G' g := is_match_at g

theorem algorithm_requirements_bundle.trivial_compatibility_instance : induction_scheme_wrapper_number_field_approximation_and_witt_vectors height_bound_main.perturbation_existence := by
  intro a G G' hG γ Φ B _ _ _ s 𝓜 I g hH hC hB
  exact ⟨hensel_lifting_filtration.evaluation_bound_witt_vector_hensel_filtration 𝓜,
    (height_bound_main.complexity_bound_of_system hB).trans (lift_growth_lower_bound_height_bound_main_2 hG g),
    height_bound_main.approximation_extension_with_coefficient_control hensel_lifting_filtration.lifting_coefficient_bound_holds 𝓜 I hH hC⟩

end multivariate_polynomial_homogeneous.witt_vector_height_assembly.step_finite_decomposition
