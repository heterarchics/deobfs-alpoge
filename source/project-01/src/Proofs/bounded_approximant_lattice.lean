import Proofs.witt_vector_coefficients_2
import Proofs.witt_vector_filtration_5
import Proofs.witt_vector_evaluation_5

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

private theorem existence_of_bounded_approximant_witt_vector_filtration_main {r w : D.Field} (hr : r ∈ D.kernel_eval_hom)
    (hw : w ∈ D.matrix_image D.exponent_bound_witt_vector_filtration_main) :
    ∃ Q : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α,
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeff_zero_power ^ D.degree_bound_gaussian_theta_transformations_2 * (r * w) ∧
      D.pullback_hom_alpha Q ∈ (D.iterate_next 0 ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (D.c ^ 2 : ℕ) := by
  have h4 : (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main ≤ D.c := by
    have e1 : (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main := by
      calc (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main = 1 * ((D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main) := (one_mul _).symm
        _ ≤ 4 * (D.n + 1) * ((D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have e2 : 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main ≤
        (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1) :=
      calc _ ≤ 4 * (D.n + 1) * (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main + D.n * D.N + D.N + 1 := by omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
    exact e1.trans (e2.trans D.D_c_upper_bound)
  have degree_le_x : D.k ≤ D.k' := by
    have h1 : D.k ≤ D.exponent_bound_witt_vector_filtration_main := by
      have hw : D.k ≤ D.lipschitz_evaluation_step_threshold_formula := by
        unfold lipschitz_evaluation_step_threshold_formula
        calc D.k ≤ D.k + 1 := Nat.le_succ _
          _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
      unfold exponent_bound_witt_vector_filtration_main
      calc D.k ≤ D.lipschitz_evaluation_step_threshold_formula := hw
        _ ≤ 2 * D.lipschitz_evaluation_step_threshold_formula := by omega
        _ ≤ 2 * D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) := Nat.le_mul_of_pos_right _ h2
    have h2 : D.exponent_bound_witt_vector_filtration_main ≤ (D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main := Nat.le_mul_of_pos_left _ (by omega)
    have h3 : D.c ≤ D.c ^ 3 := Nat.le_self_pow (by norm_num) _
    exact h1.trans (h2.trans (h4.trans (h3.trans D.c_cube_le_k)))
  obtain ⟨Z, -, hz_property, morphism_evaluation_at_points⟩ := D.dep_col_in_span hr degree_le_x
  obtain ⟨O, hO, h_degree_bound_36⟩ := D.lattice_bound hw
  refine ⟨Z * O, ?_, ?_⟩
  · rw [map_mul, hz_property, h_degree_bound_36, degree_bound_gaussian_theta_transformations_2]; ring
  rw [map_mul]
  refine Submodule.mul_mem_mul (Submodule.mem_sup_right morphism_evaluation_at_points) ?_
  have h_comap_bound : D.pullback_hom_alpha O ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 ((D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main : ℕ) :=
    ((D.main_existence_result (fun a : α => ((Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)))
      (Sum.inl_injective.comp Sum.inl_injective)).1 1 _ O hO)
  refine bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.filtered_module_monotone_in_threshold h_comap_bound ?_
  have h5 : D.c ≤ D.c ^ 2 := Nat.le_self_pow (by norm_num) _
  exact_mod_cast h4.trans h5

theorem chain_of_submodules_trivial (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) : D.submodule_weight_bounds 𝒞 0 := by
  intro y hy Q hQ
  rw [pow_zero, pow_one, h𝒞.1, bot_sup_eq] at hy
  have hle : D.matrix_image (D.coefficient_def 0) ≤ D.matrix_image D.exponent_bound_witt_vector_filtration_main :=
    D.matrix_span_monotone (by
      exact_mod_cast Nat.le_of_add_right_le (D.D_plus_term_le (Nat.zero_le _)))
  obtain ⟨Q', hQ', hmem⟩ : ∃ Q' : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α,
      algebraMap _ D.Field Q' = algebraMap _ D.Field D.coeff_zero_power ^ D.degree_bound_gaussian_theta_transformations_2 * y ∧
      D.pullback_hom_alpha Q' ∈ (D.iterate_next 0 ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (D.c ^ 2 : ℕ) := by
    refine Submodule.mul_induction_on hy (fun r hr w hw => D.existence_of_bounded_approximant_witt_vector_filtration_main hr (hle hw)) ?_
    rintro x z ⟨restricted_subring_mem, hx, hQx⟩ ⟨restricted_subring_def, hz, hQz⟩
    exact ⟨restricted_subring_mem + restricted_subring_def, by rw [map_add, hx, hz, mul_add], by rw [map_add]; exact add_mem hQx hQz⟩
  have : Q = Q' := IsFractionRing.injective (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) D.Field (hQ.trans hQ'.symm)
  subst this
  simpa using hmem

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
