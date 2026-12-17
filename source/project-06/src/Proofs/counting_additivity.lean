import Proofs.fiber_degree_bound_chain_3

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

def additivity_of_counting_property : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ξ : encoding_function_type W n) (κ : ℝ) (ζ : greedy_basis_inductive W n),
  encoding_properties ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_over_Zp p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2 (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M),
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → Function.Injective (Sum.elim top bot) →
    Function.Injective (fun v => (N v : ZMod p)) →
    fiber_degree_bound_structure ξ κ Z w top bot N s a b₁ c₁ → fiber_degree_bound_structure ξ κ Z w top bot N s a b₂ c₂ →
    fiber_degree_bound_structure ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def main_conjunction_of_hypotheses_fiber_degree_bound_chain : Prop := conjecture_main_implication → inner_product_bounds_zmod → additivity_of_counting_property → canonical_bound_property → coefficient_support_property →
  existence_property_fiber_degree_bound_chain → full_conditions_bundle.witt_ideal_teichmuller_lift → fibre_bound_hypothesis

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
