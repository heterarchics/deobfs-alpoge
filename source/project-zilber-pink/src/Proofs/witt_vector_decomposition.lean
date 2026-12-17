import Proofs.witt_vector_divisibility
import Proofs.witt_vector_height_bound

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski
open bounded_height_framework.height_bound_framework (intersection_submodule_height_bound_framework_4 scaled_span_submodule bound_q_s_l_m bound_r_s_l_m bound_s_l_m_alt bound_q_m bound_s_l_m global_bound_constant)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (graded_subgroup_construction witt_vector_coefficient_valuation_bounds weighted_homogeneous_ideal_bound ghost_component_weight finsupp_p_weight bound_div_16)
open bounded_height_framework.height_bound_framework (homogeneous_decomposition_height_bound_framework_4)
open entropy_decomposition_determinant.module_map_teichmuller.prime_factorization_radical_bounds (ex)

def witt_product_polynomial (K : Type) [CommRing K] (r : ℕ) : MvPolynomial (move_type r) K := ∏ j, X (move_type.index_var j) ^ (ex r j - 1)

def witt_main_theorem_part1 : Prop := graded_subgroup_construction → witt_vector_coefficient_valuation_bounds → witt_vector_truncation_bound_weighted_homogeneous_ideal_bound → teichmuller_divisibility_factorization → weighted_homogeneous_ideal_bound → valuation_divisibility_descent →
  homogeneous_decomposition_height_bound_framework_4 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) (N₀ : ℕ),
    P ∈ intersection_submodule_height_bound_framework_4 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (finsupp_p_weight p (const_fin_fun 2 (m + 1))) N₀ →
    ∃ triplet_structure : main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m),
      variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * ev K _ (base_pair p K r m) P -
          variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * triplet_structure ∈
        submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ) ∧
      triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ) ∧
      ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
        triplet_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ
          ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta)

def witt_subring_supported_away : Prop := graded_subgroup_construction → witt_vector_coefficient_valuation_bounds → witt_vector_truncation_bound_weighted_homogeneous_ideal_bound → teichmuller_divisibility_factorization → coprime_factorization_descent_weighted_homogeneous_ideal_bound → homogeneous_decomposition_height_bound_framework_4 →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (P : main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun 2 (m + 1))) (N₀ : ℕ),
    P ∈ intersection_submodule_height_bound_framework_4 p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s →
    P.IsWeightedHomogeneous (finsupp_p_weight p (const_fin_fun 2 (m + 1))) N₀ →
    ev K _ (base_pair p K r m) P ∈
      (Submodule.span K {conjugate_tau p (ring_dim r m) K (witt_product_polynomial K r) ^ bound_s_l_m_alt s l m} ⊔
          submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M)) *
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (bound_div_16 q r s l m κ : ℝ)

def witt_main_theorem_part3 : Prop := ghost_component_weight → witt_main_theorem_part1 → witt_subring_supported_away → frobenius_coefficient_identities →
  ∀ (q s l m κ r k : ℕ), 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K), IsUnit g₀ → Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ →
    IsUnit M → ∀ (h : MvPolynomial (Fin 2) K) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    conjugate_tau p _ K h ∈ scaled_span_submodule p K m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∃ (n : ℕ) (triplet_structure A : Fin n → main_hypotheses_bundle_automorphic_transfer_framework_2 K (ring_dim r m)),
      variable_to_witt p K r m move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m *
            conjugate_tau p (ring_dim r m) K (aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) -
          ∑ j, variable_to_witt p K r m move_type.beta ^ bound_r_s_l_m r s l m * triplet_structure j * A j ∈
        submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * bound_div_16 q r s l m κ : ℝ) ∧
      ∀ j, A j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 κ ∧ triplet_structure j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (2 * bound_div_16 q r s l m κ : ℝ) ∧
        (∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
          triplet_structure j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ
            ((bound_q_s_l_m q s l m + bound_s_l_m s l m) * height_bound_max_expression q r τ - bound_r_s_l_m r s l m * τ move_type.beta)) ∧
        triplet_structure j ∈ (Submodule.span K {variable_to_witt p K r m move_type.lead ^ bound_s_l_m_alt s l m} ⊔
            submodule_from_polys p K r m k (polynomial_from_product p K r (bound_q_m q m) g₀ θ s₀ n₀ M)) *
          weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (4 * bound_div_16 q r s l m κ : ℝ)

end bounded_height_framework.algebraic_number_theory_minkowski.complex_structure_matrix.polynomial_data_structure
