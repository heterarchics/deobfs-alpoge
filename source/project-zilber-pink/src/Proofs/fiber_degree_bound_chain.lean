import Proofs.matrix_row_swap_helpers

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

def witt_matrix_row_combination_invariance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ),
    encoding_properties ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_over_Zp p)) (j : Fin n) (N N' s : witt_vector_over_Zp p), proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w →
      IsUnit (N - N') →
      ξ Z (matrix_row_swap N w) (indicator_pair_function j) ⊞₂ ξ Z (matrix_row_swap N' w) (indicator_pair_function j) = ξ Z (matrix_row_swap s w) (two_weight_function j)

def quadratic_form_identities : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ),
    encoding_properties ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_over_Zp p)) (j : Fin n), proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w →
      p_adic_norm_formula (ξ Z w (indicator_pair_function j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      fin_sum_inclusion (ξ Z w (indicator_pair_function j)) (ξ Z w (two_weight_function j)) = 2 * p_adic_norm_formula (ξ Z w (indicator_pair_function j)) ^ 2 - κ ∧
      fin_sum_inclusion (ξ Z w (two_weight_function j)) (ξ Z w (two_weight_function j)) + 4 * p_adic_norm_formula (ξ Z w (indicator_pair_function j)) ^ 2 -
        4 * fin_sum_inclusion (ξ Z w (indicator_pair_function j)) (ξ Z w (two_weight_function j)) = 2 * κ

def metric_shift_distance_bounds : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * p_adic_norm_formula z ^ 2 - κ ≤ fin_sum_inclusion h z → dist h V ≤ c * p_adic_norm_formula z → fin_sum_inclusion z V = 2 * p_adic_norm_formula z ^ 2 - κ →
    fin_sum_inclusion V V + 4 * p_adic_norm_formula z ^ 2 - 4 * fin_sum_inclusion z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def orthogonal_branch_evaluation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (κ : ℝ),
    encoding_properties ζ ξ κ → encoding_packing_bound ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → saturation_set → ZMod (p ^ n))
      (w : Matrix Bool A (witt_vector_over_Zp p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0) (s : witt_vector_over_Zp p),
      proper_analytic_action_data (fun ω α => Z α ω) → matrix_factorization_of_submodule w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : witt_vector_over_Zp p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * p_adic_norm_formula (ξ Z (matrix_row_swap s w) (indicator_pair_function j)) ^ 2 - κ ≤
        fin_sum_inclusion (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) (fun v => c v • ξ Z (matrix_row_swap (N v : witt_vector_over_Zp p) w) (indicator_pair_function j))
          (constant_term_to_one_point s)) (ξ Z (matrix_row_swap s w) (indicator_pair_function j))

def distance_sum_bound_fiber_degree_bound_chain_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F)
    (s : witt_vector_over_Zp p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u (constant_term_to_one_point s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k, p_adic_norm_formula (u v.succ.succ)

def teichmuller_update_unit_preservation : Prop := witt_matrix_row_combination_invariance → quadratic_form_identities → metric_shift_distance_bounds → orthogonal_branch_evaluation → distance_sum_bound_fiber_degree_bound_chain_2 → fibre_transfer_hypothesis

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
