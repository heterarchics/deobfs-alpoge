import Proofs.minkowski_constraint_system
import Proofs.height_bound_framework

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField bounded_height_framework.height_bound_monomial_system bounded_height_framework.height_bound_framework

def sum_elim_shifted_fin_embedding (r : ℕ) : height_bound_framework.move_type r → index_type_algebraic_number_theory_minkowski r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def constant_zero_sequence (r : ℕ) : ℕ → index_type_algebraic_number_theory_minkowski r
  | 0 => .inl 7
  | _ + 1 => .inl 0

def recursive_sequence_base_and_step (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => bound_s_l_m_alt s l m
  | _ + 1 => power_sum_coefficient_sequence 1 q s l m κ 1

def product_linear_factors_witt_vector_height_bounds_3 {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

def main_existence_statement_witt_vector_height_bounds_3 : Prop :=
  ∀ q s l m κ r k : ℕ, main_existence_property_height_bound_framework_4 q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l → global_bound_constant 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : witt_vector_over_Zp p) (θ : Fin q → witt_vector_over_Zp p) (s₀ n₀ M : witt_vector_over_Zp p), IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : index_type_algebraic_number_theory_minkowski r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, map_stab p (fun _ : index_type_algebraic_number_theory_minkowski r => m + 1) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X (.inl 0) ^ E) ∈
        Witt_null_submodule_construction p (m + 1) k (constraint_system_algebraic_number_theory_minkowski r (bound_q_m q m) (product_linear_factors_witt_vector_height_bounds_3 g₀ θ) s₀ n₀ M) (constant_zero_sequence r)
          (recursive_sequence_base_and_step q s l m κ) τ (weight_function_diophantine_complexity_bounds 1 q r s l m κ (τ ∘ sum_elim_shifted_fin_embedding r)) 2

end bounded_height_framework.algebraic_number_theory_minkowski.monic_homogeneous_degree_condition
