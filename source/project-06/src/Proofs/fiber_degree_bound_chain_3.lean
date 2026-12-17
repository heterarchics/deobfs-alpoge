import Proofs.entropy_fiber_bounds_2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

def conjecture_main_implication : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ξ : encoding_function_type W n) (κ : ℝ) (ζ : greedy_basis_inductive W n),
  encoding_properties ζ ξ κ → quadratic_entropy_inequality_def ξ κ → encoding_packing_bound ξ κ

def inner_product_bounds_zmod : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ξ : encoding_function_type W n) (κ : ℝ) (ζ : greedy_basis_inductive W n),
  encoding_properties ζ ξ κ → existence_of_fiber_bound_property ξ κ → quadratic_entropy_inequality_def ξ κ

def additivity_property_fiber_degree_bound_chain : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ξ : encoding_function_type W n) (κ : ℝ) (ζ : greedy_basis_inductive W n),
  encoding_properties ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_over_Zp p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2 (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M),
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → Function.Injective (Sum.elim top bot) →
    fiber_degree_bound_structure ξ κ Z w top bot N s a b₁ c₁ → fiber_degree_bound_structure ξ κ Z w top bot N s a b₂ c₂ →
    fiber_degree_bound_structure ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def canonical_bound_property : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ξ : encoding_function_type W n) (κ : ℝ) (ζ : greedy_basis_inductive W n),
  encoding_properties ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_over_Zp p)
    (a b : σ × Fin n → ℝ≥0), uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    fiber_degree_bound_structure ξ κ Z w top bot N s a b (matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2.card_le_pow_self (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) (ξ Z w b))

open Classical in
def coefficient_support_property : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ξ : encoding_function_type W n) (κ : ℝ) (ζ : greedy_basis_inductive W n),
  encoding_properties ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_over_Zp p)
    (a : σ × Fin n → ℝ≥0) (β : B) (c : matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2 (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M),
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → Function.Injective (Sum.elim top bot) →
    single_swap_fiber_bound_structure ξ κ Z w (top β) (bot β) (indicator_on_two_labels (top β) (bot β) a)
      (insert ((s.coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Finset.univ.image fun v => ((N v : witt_vector_over_Zp p).coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) c →
    fiber_degree_bound_structure ξ κ Z w top bot N s a (indicator_on_two_labels (top β) (bot β) a) c

def existence_property_fiber_degree_bound_chain : Prop := p_adic_separation_and_convergence → full_conditions_bundle.witt_ideal_teichmuller_lift →
  zeta_xi_predicate_quantifier fun {p} _ _ {_} {n} ζ ξ κ => transport_condition ξ → encoding_properties ζ ξ κ → action_condition_algebraic_number_theory_minkowski ζ ξ κ →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → product_finite_type → ZMod (p ^ n))
      (w : Matrix σ A (witt_vector_over_Zp p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)), α ≠ γ →
      uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      interleave_condition (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, single_swap_fiber_bound_structure ξ κ Z w α γ e F c

def main_theorem_hypotheses_fiber_degree_bound_chain : Prop := conjecture_main_implication → inner_product_bounds_zmod → additivity_property_fiber_degree_bound_chain → canonical_bound_property → coefficient_support_property →
  existence_property_fiber_degree_bound_chain → full_conditions_bundle.witt_ideal_teichmuller_lift → fibre_bound_hypothesis

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
