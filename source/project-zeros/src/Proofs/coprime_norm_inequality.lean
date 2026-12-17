module
public import Proofs.sylvester_module_height
public import Proofs.diophantine_lattice_approximation

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence.coprime_norm_extension
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.coprime_polynomial_existence
open spectral_character_approximation.lattice_gl2_resultant

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {F G : K[X]} {𝔟 : integral_element_structure M}

theorem coprime_norm_inequality
    (H : ∀ (F G : K[X]) (𝔟 : integral_element_structure M), IsCoprime F G → 1 ≤ max_nat_degree F G → 𝔟.bdd_above_condition →
      reduce_modulo_place F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) → ∀ z : M.F,
        (boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G ((0 : K) : OnePoint K)) F G) : ℝ) * 𝔟.lipschitz_extension (matrix_from_fin3 (reduce_modulo_place F G ((0 : K) : OnePoint K))) z ≤
          (generated_module_def F G (max_nat_degree F G) 𝔟).lipschitz_extension (matrix_from_fin3 ((0 : K) : OnePoint K)) ((boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G ((0 : K) : OnePoint K)) F G) : ℝ≥0) • z))
    (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (h_basis_le : 𝔟.bdd_above_condition) (s : OnePoint K) (z : M.F) :
    (boundary_weight_probabilistic_independence_bounds s (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G s) F G) : ℝ) * 𝔟.lipschitz_extension (matrix_from_fin3 (reduce_modulo_place F G s)) z ≤
      (generated_module_def F G (max_nat_degree F G) 𝔟).lipschitz_extension (matrix_from_fin3 s) ((boundary_weight_probabilistic_independence_bounds s (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G s) F G) : ℝ≥0) • z) := by
  classical
  have hF : F.natDegree ≤ max_nat_degree F G := le_max_left _ _
  have hG : G.natDegree ≤ max_nat_degree F G := le_max_right _ _
  obtain ⟨β, hβ⟩ := gl2_transitive_on_one_point s
  obtain ⟨α, hα⟩ := gl2_transitive_on_one_point (reduce_modulo_place F G s)
  have base := fun (N : Finset Unit) (A : ℕ) => gl_action_preserves_coprimality_and_invariants β (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => reduce_modulo_place F G s) hFG
  have h_coprime_4 := (base ∅ 0).1
  have fibre := fun (N : Finset Unit) (A : ℕ) => gl_linear_combination_coprimality α⁻¹ (fun _ : Unit => A) N
    (fun _ => ((0 : K) : OnePoint K)) (fun _ => reduce_modulo_place F G s) h_coprime_4
  set product_term_definition := gl_action_on_polynomial β (max_nat_degree F G) F with spectrum_map_composition_2
  set wronskian_valuation_bounds := gl_action_on_polynomial β (max_nat_degree F G) G with wronskian_valuation_bounds_2
  set zmod_two := C ((α⁻¹ : GL (Fin 2) K) 1 0) * wronskian_valuation_bounds + C ((α⁻¹ : GL (Fin 2) K) 1 1) * product_term_definition with zmod_two_2
  set G2 := C ((α⁻¹ : GL (Fin 2) K) 0 0) * wronskian_valuation_bounds + C ((α⁻¹ : GL (Fin 2) K) 0 1) * product_term_definition with term_pfijol
  have coprime_squares : IsCoprime zmod_two G2 := (fibre ∅ 0).1
  have house_zero_eq_zero_house_function_and_theta_polynomials : (α⁻¹ : GL (Fin 2) K) • reduce_modulo_place F G s = ((0 : K) : OnePoint K) := by
    rw [← hα, inv_smul_smul]
  have complex_sign_to_zmod2 : reduce_modulo_place zmod_two G2 ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K) := by
    rw [(fibre ∅ 0).2.2, (base ∅ 0).2.2, hβ, house_zero_eq_zero_house_function_and_theta_polynomials]
  have h_last_component_47 : max_nat_degree product_term_definition wronskian_valuation_bounds = max_nat_degree F G := by
    have := (base ∅ 0).2.1
    rw [empty_index_eq_neg_two_times, empty_index_eq_neg_two_times] at this
    omega
  have group_prop_last : max_nat_degree zmod_two G2 = max_nat_degree F G := by
    have := (fibre ∅ 0).2.1
    rw [empty_index_eq_neg_two_times, empty_index_eq_neg_two_times] at this
    omega
  have hδ2 : 1 ≤ max_nat_degree zmod_two G2 := group_prop_last ▸ hδ
  have add_order_eq_n : boundary_weight_probabilistic_independence_bounds s (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G s) F G) =
      boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree zmod_two G2) (linear_combination_at_point ((0 : K) : OnePoint K) zmod_two G2) := by
    apply cancellation_implies_equality (nonzero_for_coprime hFG hδ _) (nonzero_for_coprime coprime_squares hδ2 _)
    have h1 := (base Finset.univ (boundary_weight_probabilistic_independence_bounds s (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G s) F G) +
      boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree zmod_two G2) (linear_combination_at_point ((0 : K) : OnePoint K) zmod_two G2))).2.1
    have h2 := (fibre Finset.univ (boundary_weight_probabilistic_independence_bounds s (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G s) F G) +
      boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree zmod_two G2) (linear_combination_at_point ((0 : K) : OnePoint K) zmod_two G2))).2.1
    rw [unit_index_decomposition, unit_index_decomposition] at h1 h2
    simp only [hβ, house_zero_eq_zero_house_function_and_theta_polynomials] at h1 h2
    omega
  have hB : generated_module_def zmod_two G2 (max_nat_degree F G) (𝔟.gamma_order_equiv α) = (generated_module_def F G (max_nat_degree F G) 𝔟).gamma_order_equiv β := by
    apply integral_element_structure.ext
    funext e
    show approximation_data_field_sieve_construction.polynomial_closure_of_family (sup_module_map_def zmod_two G2 (max_nat_degree F G) (𝔟.gamma_order_equiv α).b) e =
      ((sup_module_map_def F G (max_nat_degree F G) 𝔟.b).polynomial_closure_of_family e).map (matrix_from_poly_coeffs (β : Matrix (Fin 2) (Fin 2) K) e)
    rw [lattice_map_equality]
    congr 1
    funext e'
    exact (lattice_transform_polynomial_action α β hF hG rfl rfl 𝔟.b e').symm
  have hfin : (𝔟.gamma_order_equiv α).bdd_above_condition := (integral_element_structure.basis_transform_preserves_invariants 𝔟 α).2.1.2 h_basis_le
  have hH := H zmod_two G2 (𝔟.gamma_order_equiv α) coprime_squares hδ2 hfin complex_sign_to_zmod2 z
  rw [complex_sign_to_zmod2, ← add_order_eq_n, group_prop_last, hB, gl_twist_ring_hom_communication.twisted_basis_eval_commutes_with_gl, gl_twist_ring_hom_communication.twisted_basis_eval_commutes_with_gl, hβ, hα] at hH
  exact hH

end spectral_character_approximation.coprime_polynomial_existence.coprime_norm_extension
