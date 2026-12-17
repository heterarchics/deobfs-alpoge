module
public import Proofs.witt_weighted_homogeneous_ideal
public import Proofs.homogeneous_ideal_bound
public import Proofs.lagrange_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_framework.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

def bound_div_16 (q r s l m κ : ℕ) : ℕ := global_bound_constant 1 q r s l m κ / 16

def polynomial_from_product (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r K' : ℕ) {q : ℕ} (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (s₀ n₀ M : WittVector p K) : Fin 5 → MvPolynomial (move_type r) (WittVector p K) :=
  constraint_vector (WittVector p K) r K' (C g₀ * ∏ v, (X 1 - C (θ v) * X 0)) s₀ n₀ M

def witt_main_theorem_part1 : Prop := graded_subgroup_construction → witt_vector_coefficient_valuation_bounds → witt_vector_truncation_bound_weighted_homogeneous_ideal_bound → teichmuller_divisibility_factorization → weighted_homogeneous_ideal_bound → valuation_divisibility_descent →
  homogeneous_decomposition_height_bound_framework_4 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (N₀ : ℕ),
    P ∈ intersection_submodule_height_bound_framework_4 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (weight_power_map p (const_fin_fun 2 (m + 1))) N₀ →
    ∃ tree_truncation_data : computable_with_exp_bound K (ring_dim r m),
      variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P -
          variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_truncation_data ∈
        submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ) ∧
      tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ) ∧
      ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
        tree_truncation_data ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ
          ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta)

def witt_subring_supported_away : Prop := graded_subgroup_construction → witt_vector_coefficient_valuation_bounds → witt_vector_truncation_bound_weighted_homogeneous_ideal_bound → teichmuller_divisibility_factorization → coprime_factorization_descent_weighted_homogeneous_ideal_bound → homogeneous_decomposition_height_bound_framework_4 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : computable_with_exp_bound K (const_fin_fun 2 (m + 1))) (N₀ : ℕ),
    P ∈ intersection_submodule_height_bound_framework_4 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (weight_power_map p (const_fin_fun 2 (m + 1))) N₀ →
    ev K _ (base_pair p K r m) P ∈
      (Submodule.span K {map_stab p (ring_dim r m) K (witt_product_polynomial K r) ^ bound_s_l_m_alt s l m} ⊔
          submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ)

def witt_main_theorem_part3 : Prop := ghost_component_weight → witt_main_theorem_part1 → witt_subring_supported_away → frobenius_coefficient_identities →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    map_stab p _ K h ∈ scaled_span_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (tree_truncation_data A : Fin n → computable_with_exp_bound K (ring_dim r m)),
      variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
            map_stab p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) -
          ∑ j, variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * tree_truncation_data j * A j ∈
        submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * bound_div_16 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 κ ∧ tree_truncation_data j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * bound_div_16 q r s l m κ : ℝ) ∧
        (∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
          tree_truncation_data j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ
            ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta)) ∧
        tree_truncation_data j ∈ (Submodule.span K {variable_to_witt p K r m move_type.lead ^ bound_s_l_m_alt s l m} ⊔
            submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * bound_div_16 q r s l m κ : ℝ)

def main_submodule_inclusion : Prop := witt_main_theorem_part3 → ghost_component_weight → witt_main_theorem_part1 → witt_subring_supported_away → frobenius_coefficient_identities → witt_vector_map_rename_properties →
  ∀ q s l m κ d r k : ℕ, 1 ≤ d → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant d q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (L : WittVectorDataStructure p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d q)
    (h : Fin d → MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : Fin d → ℕ),
    (∀ i, (h i).IsHomogeneous (δ i) ∧ δ i ≤ κ ∧
      map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h i) ∈
        scaled_span_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m (L.root i) (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s (δ i)) →
    ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
    map_stab p (constant_level_map d r m) _ (factored_polynomial (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r (bound_q_s_l_m q s l m) (power_sum_coefficient_sequence d q s l m κ) h δ 0) ∈
      (null_submodule_with_weights p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k (L.bounded_coeff_set r (bound_q_m q m)) τ (weight_function_diophantine_complexity_bounds d q r s l m κ τ)
          (power_sum_coefficient_sequence d q s l m κ) 1 ⊔
        submodule_from_polynomials p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) d r m k (L.bounded_coeff_set r (bound_q_m q m))) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (constant_level_map d r m) _ 1 ((global_bound_constant d q r s l m κ / 2 : ℕ) : ℝ)

end bounded_height_framework.height_bound_framework.polynomial_data_structure
