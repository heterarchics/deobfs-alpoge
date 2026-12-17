import Proofs.witt_vector_convergence

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.algebraic_number_theory_minkowski

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def top_bot_entropy_difference (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (top_val n κ (fun j => a (top β, j)) - top_val n κ fun j => a (bot β, j))

def quadratic_entropy_inequality_def (ξ : encoding_function_type W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_over_Zp p),
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → Function.Injective (Sum.elim top bot) →
    (∀ β, interleave_condition (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : witt_vector_over_Zp p))) →
    k * poly_resultant (ξ Z w a) ^ 2 - top_bot_entropy_difference κ top bot a ≤
      inner_product_form (mackey_prime_characteristic p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) (fun v => ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) (constant_term_to_one_point s))
        (ξ Z (matrix_sum_elim_construction top bot s w) a)

structure fiber_degree_bound_structure (ξ : encoding_function_type W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : witt_vector_over_Zp p)
    (a b : σ × Fin n → ℝ≥0) (c : matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2 (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M) : Prop where
  fin : c.martingale_integrable
  fib : c.ef (constant_term_to_one_point s) = ξ Z (matrix_sum_elim_construction top bot s w) b
  lifted_polynomial : ∀ᶠ t in cofinite, c.ef (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = ξ Z (matrix_sum_elim_construction top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, inner_product_form (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) b) -
      top_bot_entropy_difference κ top bot b ≤ ∑ v, c.congruence_bound (embed_zmod_to_algebraic_closure (N v : ZMod p)) (ξ Z (matrix_sum_elim_construction top bot (N v : witt_vector_over_Zp p) w) a) - c.sup_value

def existence_of_fiber_bound_property (ξ : encoding_function_type W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : witt_vector_over_Zp p),
    uniform_random_variable (fun ω α => Z α ω) → matrix_submodule_retraction w → Function.Injective (Sum.elim top bot) →
    (∀ β, interleave_condition (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : witt_vector_over_Zp p))) → ∃ c, fiber_degree_bound_structure ξ κ Z w top bot N s a a c

def single_swap_matrix_update {A σ : Type} [DecidableEq σ] (α γ : σ) (t : witt_vector_over_Zp p) (w : Matrix σ A (witt_vector_over_Zp p)) : Matrix σ A (witt_vector_over_Zp p) :=
  matrix_sum_elim_construction (fun _ : Unit => α) (fun _ => γ) t w

structure single_swap_fiber_bound_structure (ξ : encoding_function_type W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → product_finite_type → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_over_Zp p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))
    (c : matrix_step_filtration_foundations.transcendental_extension_transcendental_valuation_approximation_2 (matrix_step_filtration_foundations.chain_threshold_structure.iterated_frobenius (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p) W.M) : Prop where
  fin : c.martingale_integrable
  dg : c.sup_value ≤ top_val n κ (fun j => e (α, j)) - top_val n κ fun j => e (γ, j)
  fib : ∃ B : Finset (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p), Disjoint B F ∧ ∀ t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, t ∉ B → ∀ t' : witt_vector_over_Zp p, t'.coeff 0 = t →
    c.ef (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) = ξ Z (single_swap_matrix_update α γ t' w) e ∧
      poly_resultant (ξ Z w e) ^ 2 ≤ c.congruence_bound (t : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (ξ Z (single_swap_matrix_update α γ t' w) e)

def indicator_on_two_labels {σ : Type} [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∨ x.1 = γ then a x else 0

end bounded_height_framework.algebraic_number_theory_minkowski.full_conditions_bundle.step_function_structure_matrix_step_filtration_foundations
