import Proofs.sieve_functional_additivity
import Proofs.fiber_degree_base_case

open scoped NNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

open Classical in
def inductive_hypothesis_prop : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ξ : morphism_family_type W n) (κ : ℝ) (ζ : greedy_basis_inductive W n),
  good_morphism_structure ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_over_Zp p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : matrix_step_filtration_foundations.martingale_type_via_monotone_linear_growth (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M),
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → Function.Injective (Sum.elim top bot) →
    (∀ β', interleave_condition (fun i => a (top β', i)) fun i => a (bot β', i)) →
    single_swap_fiber_bound_structure ξ κ Z w (top β) (bot β) (indicator_pair_def (top β) (bot β) j)
      (insert ((s.coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (Finset.univ.image fun v => ((N v : witt_vector_over_Zp p).coeff 0 : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) c →
    fiber_degree_bound_structure ξ κ Z w top bot N s a (θ • indicator_pair_def (top β) (bot β) j) (θ • c)

def main_prop_chain : Prop := conjecture_main_implication → inner_product_bounds_zmod → additivity_of_sieve_functional → canonical_bound_property → inductive_hypothesis_prop →
  frobenius_teichmuller_torsion_free → witt_vector_approximation → full_conditions_bundle.witt_ideal_teichmuller_lift → limit_transfer_property_algebraic_number_theory_minkowski_3

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
