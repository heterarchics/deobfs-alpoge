import Proofs.witt_vector_decomposition
import Proofs.witt_vector_height

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_monomial_system bounded_height_framework.algebraic_number_theory_minkowski bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open bounded_height_framework.height_bound_framework (scaled_span_submodule bound_q_s_l_m bound_q_m global_bound_constant weight_function_diophantine_complexity_bounds)
open bounded_height_framework.height_bound_framework.polynomial_data_structure (ghost_component_weight)

def build_submodule_family (p : ℕ) [Fact p.Prime] (q s l m κ r k : ℕ) {n : ℕ} (g₀ : witt_vector_over_Zp p) (θ : Fin n → witt_vector_over_Zp p) (s₀ n₀ M : witt_vector_over_Zp p)
    (τ : move_type r → ℝ) : ℕ → Submodule (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ring_dim r m)) :=
  Witt_null_submodule_construction p (m + 1) k (constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) (product_linear_factors_witt_vector_height_bounds_3 g₀ θ) s₀ n₀ M) (constant_zero_sequence r) (recursive_sequence_base_and_step q s l m κ) τ
    (weight_function_diophantine_complexity_bounds 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r))

def shifted_embedding_fixpoints : Prop :=
  ∀ (K : Type) [Field K] (r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (c : K), h ≠ 0 → h.IsHomogeneous δ → c ≠ 0 →
    ∃ Q₁ Q₂ Q₃ : MvPolynomial (move_type r) K,
      Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧ Q₃.totalDegree ≤ 2 * G + δ ∧
      C c ^ G * X move_type.index_zero_index_type_constructors_3 ^ δ = aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h * Q₁ + X move_type.index_zero_index_type_constructors_3 ^ G * Q₂ +
        (X move_type.eta_index * X move_type.index_zero_index_type_constructors_3 + X move_type.theta_index * X move_type.index_one_index_type_constructors_3 - C c) * Q₃

def main_submodule_inclusion : Prop := ghost_component_weight → witt_main_theorem_part1 → witt_subring_supported_away → frobenius_coefficient_identities → witt_main_theorem_part3 →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_over_Zp p) (θ : Fin q → witt_vector_over_Zp p) (s₀ n₀ M : witt_vector_over_Zp p), IsUnit g₀ →
    Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
    map_stab p _ (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) h ∈ scaled_span_submodule p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) m θ (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
    ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
    map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h) ∈
      (build_submodule_family p q s l m κ r k g₀ θ s₀ n₀ M τ 1 ⊔
        submodule_from_polys p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k (polynomial_from_product p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r (bound_q_m q m) g₀ θ s₀ n₀ M)) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((global_bound_constant 1 q r s l m κ / 2 : ℕ) : ℝ)

def degree_bound_frobenius_twist : Prop := frobenius_coefficient_identities → shifted_embedding_fixpoints →
  ∀ q s l m κ r k : ℕ, 1 ≤ q → 2 ≤ r → global_bound_constant 1 q r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_over_Zp p) (θ : Fin q → witt_vector_over_Zp p) (s₀ n₀ M : witt_vector_over_Zp p), IsUnit M →
    ∀ (h : MvPolynomial (Fin 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
    map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ (bound_q_s_l_m q s l m + δ)) ∈
      (Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) {map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3) ^ recursive_sequence_base_and_step q s l m κ 1} ⊔
        submodule_from_polys p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r m k (polynomial_from_product p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) r (bound_q_m q m) g₀ θ s₀ n₀ M) ⊔
        Submodule.span (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
          {map_stab p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X move_type.index_zero_index_type_constructors_3 ^ bound_q_s_l_m q s l m * aeval ![X move_type.index_zero_index_type_constructors_3, X move_type.index_one_index_type_constructors_3] h)}) *
      weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((global_bound_constant 1 q r s l m κ / 2 : ℕ) : ℝ)

def monomial_weight_bounds : Prop :=
  ∀ (q s l m κ r : ℕ), 1 ≤ q → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (δ : ℕ), δ ≤ κ →
    ∀ τ : move_type r → ℝ, (∀ x, 0 ≤ τ x) →
      map_stab p (ring_dim r m) K (X move_type.index_zero_index_type_constructors_3 ^ (bound_q_s_l_m q s l m + δ)) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K 1 (global_bound_constant 1 q r s l m κ : ℝ) ∧
      map_stab p (ring_dim r m) K (X move_type.index_zero_index_type_constructors_3 ^ (bound_q_s_l_m q s l m + δ)) ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (ring_dim r m) K τ (weight_function_diophantine_complexity_bounds 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r) 1)

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition.polynomial_data_structure
