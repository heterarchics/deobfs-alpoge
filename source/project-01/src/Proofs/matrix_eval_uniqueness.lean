import Proofs.lifting_approximation_conditions

open Filter Topology
open scoped NNReal
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.module_map_teichmuller entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.E.pair_correlation_complexity bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure_zmod_p_probabilistic_independence_bounds)

section parameterized_hypothesis_scheme
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]

def identity_matrix_from_single (dep : ι → ℕ) (y : ι → witt_vector_over_Zp p) : Matrix (G.dimension_parameters dep) (G.dimension_parameters dep) (witt_vector_over_Zp p) :=
  Matrix.of (G.adjugate_matrix_from_b dep y fun a => Pi.single a 1)

def single_indicator_map (dep : ι → ℕ) : G.dimension_parameters dep → G.dimension_parameters dep → witt_vector_over_Zp p := fun a => Pi.single a 1
end parameterized_hypothesis_scheme

def matrix_construction_identities : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] {ι A : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (y : ι → witt_vector_over_Zp p) (w : G.dimension_parameters dep → A → witt_vector_over_Zp p),
    matrix_submodule_retraction (identity_matrix_from_single dep y) ∧ Matrix.of (G.adjugate_matrix_from_b dep y w) = identity_matrix_from_single dep y * Matrix.of w

def eval_step_continuity : Prop := ∀ {α L : Type} [valued_complete_lattice L] (x : galois_setting α) (f : α → step_function_structure_entropy_decomposition_determinant L) (b : α → ℝ),
  Tendsto (fun ε => valued_lattice.val (x.eval fun a => (f a).step (b a - ε))) (𝓝[>] 0)
    (𝓝 (valued_lattice.val (x.eval fun a => (f a).step (b a))))

def lattice_eval_monotonicity : Prop := ∀ {α L : Type} [valued_complete_lattice L] (x : galois_setting α) (f g : α → step_function_structure_entropy_decomposition_determinant L) (b : α → ℝ),
  (∀ ε > 0, ∃ Θ : LatticeHom L L, (∀ u, valued_lattice.val (Θ u) = valued_lattice.val u) ∧
    x.holds_free_lattice_evaluation fun a => ∀ c, Θ ((f a).step c) ≤ (g a).step (c - ε) ∧ (g a).step c ≤ Θ ((f a).step (c - ε))) →
  valued_lattice.val (x.eval fun a => (f a).step (b a)) = valued_lattice.val (x.eval fun a => (g a).step (b a))

def syntax_tree_flattening : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
  (ξ : encoding_function_type W n) (κ : ℝ) (l : ℝ≥0) {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  (dep : ι → ℕ) (Z : A → product_finite_type → ZMod (p ^ n)) (w : G.dimension_parameters dep → A → witt_vector_over_Zp p) (σ : ℝ) (x : galois_setting (G.step_data_transference_main dep (ι → witt_vector_over_Zp p))),
    full_conditions_bundle ζ ξ κ l → proper_analytic_action_data (fun ω α => Z α ω) → matrix_submodule_retraction (Matrix.of w) →
    ∃ E : G.dimension_parameters dep → product_finite_type → ZMod (p ^ n), proper_analytic_action_data (fun ω α => E α ω) ∧
      valued_lattice.val (x.eval (step_map_x ξ Z w σ)) = valued_lattice.val (x.eval (step_map_x ξ E (single_indicator_map dep) σ))

def matrix_evaluation_uniqueness : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n)
  (ξ : encoding_function_type W n) (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
  (E E' : G.dimension_parameters dep → product_finite_type → ZMod (p ^ n)) (σ : ℝ) (x : galois_setting (G.step_data_transference_main dep (ι → witt_vector_over_Zp p))),
    full_conditions_bundle ζ ξ κ l → proper_analytic_action_data (fun ω α => E α ω) → proper_analytic_action_data (fun ω α => E' α ω) →
    valued_lattice.val (x.eval (step_map_x ξ E (single_indicator_map dep) σ)) = valued_lattice.val (x.eval (step_map_x ξ E' (single_indicator_map dep) σ))

end bounded_height_framework_2.algebraic_number_theory_minkowski.evaluation_continuity_factorization
