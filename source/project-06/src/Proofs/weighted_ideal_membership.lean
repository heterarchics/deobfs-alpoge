module
public import Proofs.homogeneous_ideal_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

def conditional_polynomial_degree_bounds : Prop := frobenius_coefficient_identities → witt_vector_map_rename_properties → bivariate_poly_degree_swap →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → global_bound_constant d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : WittVectorDataStructure p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : Fin d → ℕ),
    (∀ i, h i ≠ 0 ∧ (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) → ∀ j < d,
    map_stab p (constant_level_map d r m) _ (factored_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r (bound_q_s_l_m q s l m) (power_sum_coefficient_sequence d q s l m κ) h δ (j + 1)) ∈
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {(∏ i, map_stab p (constant_level_map d r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (move_type.index_zero_index_type_constructors_3, i))) ^ power_sum_coefficient_sequence d q s l m κ (j + 1)} ⊔
        submodule_from_polynomials p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k (L.bounded_coeff_set r (bound_q_m q m)) ⊔
        Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {map_stab p (constant_level_map d r m) _ (factored_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r (bound_q_s_l_m q s l m) (power_sum_coefficient_sequence d q s l m κ) h δ j)}) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) _ 1 ((global_bound_constant d q r s l m κ / 2 : ℕ) : ℝ)

def weight_set_algebraic_closure : Prop :=
  ∀ (q s l m κ d r : ℕ), 1 ≤ d → 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ), (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ) →
    ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
      map_stab p (constant_level_map d r m) K (factored_polynomial K d r (bound_q_s_l_m q s l m) (power_sum_coefficient_sequence d q s l m κ) h δ j) ∈
               weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K 1 (global_bound_constant d q r s l m κ : ℝ) ∧
        map_stab p (constant_level_map d r m) K (factored_polynomial K d r (bound_q_s_l_m q s l m) (power_sum_coefficient_sequence d q s l m κ) h δ j) ∈
          weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) K (fun x => τ x.1) (weight_function_diophantine_complexity_bounds d q r s l m κ τ j)

end bounded_height_framework.height_bound_framework.polynomial_data_structure
