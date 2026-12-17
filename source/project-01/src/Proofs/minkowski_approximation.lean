import Proofs.diophantine_approximation_estimates
import Proofs.extended_graph_flag
import Proofs.diophantine_approximation_set
import Proofs.encoding_lipschitz_packing

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework_2.algebraic_number_theory_minkowski
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions NumberField bounded_height_framework_2.E bounded_height_framework_2.E.local_field_graph_evaluation
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} (ξ : encoding_function_type W n) (Z : A → product_finite_type → ZMod (p ^ n)) (w : G.dimension_parameters dep → A → witt_vector_over_Zp p) (σ : ℝ)
def step_map_x (x : G.step_data_transference_main dep (ι → witt_vector_over_Zp p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.adjugate_matrix_from_b dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
def eval_step_composition (s : ultrafilter_limit_structure_reduction_valuation_roth) {V : Type} (y : V → ι → witt_vector_over_Zp p) (x : galois_setting (move_type ι V)) : W.M.Sub Unit :=
  (x.G_bind fun a => G.ultrafilter_limit_structure_reduction_valuation_roth.S dep s (G.map_3 y a)).eval (step_map_x ξ Z w σ)
def relative_ratio (s : ultrafilter_limit_structure_reduction_valuation_roth) : ℝ :=
  valued_lattice.rel ((G.ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ Z w σ))
    ((G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → witt_vector_over_Zp p)).eval (step_map_x ξ Z w σ))
end Values

def approximation_bound_property_algebraic_number_theory_minkowski (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : ultrafilter_limit_structure_reduction_valuation_roth, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (ξ : encoding_function_type W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → product_finite_type → ZMod (p ^ n)) (w : G.dimension_parameters dep → A → witt_vector_over_Zp p) {V : Type}
      (y : V → ι → witt_vector_over_Zp p), full_conditions_bundle ζ ξ (σ ^ 2) l → proper_analytic_action_data (fun ω α => Z α ω) → matrix_submodule_retraction (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * relative_ratio ξ Z w σ s ∧ ∀ x x' : galois_setting (move_type ι V), x.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k) → x'.holds_free_lattice_evaluation (move_type.density_condition_good_points_density k) →
        expression_node_count x + expression_node_count x' ≤ k →
        |valued_lattice.rel (eval_step_composition ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (eval_step_composition ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relative_ratio ξ Z w σ s * normalized_eval_ratio p dep (s.N * σ) y x x'| ≤ 1 / k * relative_ratio ξ Z w σ s

def number_field_approximation_algebraic_number_theory_minkowski (F : Type) [Field F] [NumberField F] (T : problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → mean_log_abs_norm M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, admissible_data_algebraic_number_theory_minkowski T Q J q M y e →
    ∃ L : local_field_structure T s m (fun v l => mean_log_abs_norm (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W T.n) (ξ : encoding_function_type W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* witt_vector_over_Zp p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → product_finite_type → ZMod (p ^ T.n))
        (w : G.dimension_parameters T.dep → A → witt_vector_over_Zp p), p ≠ q ∧ IsUnit (τ M) ∧ full_conditions_bundle ζ ξ (σ ^ 2) l ∧ proper_analytic_action_data (fun ω α => Z α ω) ∧
        matrix_submodule_retraction (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → witt_vector_over_Zp p, (∀ v l, (q : witt_vector_over_Zp p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ feasible_set_def T s, |valued_lattice.val (x.eval L.val) -
            valued_lattice.val ((x.map (G.step_data_transference_main.map fun v : valuation_ring_structure T => y' v.1)).eval (step_map_x ξ Z w σ))| ≤
              expression_node_count x * (1 / (1200 * (m : ℝ) ^ 6))

def uniform_approximation_property_algebraic_number_theory_minkowski (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ) (J : ℝ), valid_induction_hypothesis T s m → rules_have_short_pl T →
    auxiliary_bound_gaussian_theta_transformations (P m) F ≤ J → number_field_approximation_algebraic_number_theory_minkowski F T s m (P m) J

def main_implication_five_arg : Prop := ∀ D P : ℕ → ℕ, approximation_bound_property_algebraic_number_theory_minkowski D → uniform_approximation_property_algebraic_number_theory_minkowski P → diagonal_bound_property (composite_bound_p D P)

open Classical in
def covering_system_property_algebraic_number_theory_minkowski : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → probabilistic_independence_bounds.hi_embedding η l ≤ probabilistic_independence_bounds.lo η l') → 7 ≤ p →
    ∃ 𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ, (𝒥.variance_and_distance_property ∧ main_approximation_property_algebraic_number_theory_minkowski_2 𝒥) ∧ ∀ l : Λ, ∃ S : probabilistic_independence_bounds.dense_embedding_data W n l η,
      E.lattice_approximation_construction.lifted_structure_exists S ∧ ∀ (j : Fin n) E, proper_analytic_action_data E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.map_2 (S.T.G (j + 1) E)

def sieving_existence_algebraic_number_theory_minkowski : Prop :=
  ∀ {A : adelic_structure} (d : entropy_structure A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((threshold_max_approximation_framework 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : chain_threshold_structure d n, automorphic_data_axioms S (E.main_result_estimates.exponent_bound_formula_main_result_estimates n) J t ∧ growth_param_conditions n (E.main_result_estimates.exponent_bound_formula_main_result_estimates n) (E.main_result_estimates.exponent_bound_formula_main_result_estimates n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, encoding_function_type (p := P) (A.res P) n, ∀ P ∈ S.W, full_conditions_bundle (S.ζ' P) (ξ P) S.κ' S.lam

def implication_covering_to_sieving : Prop := covering_system_property_algebraic_number_theory_minkowski → sieving_existence_algebraic_number_theory_minkowski

end bounded_height_framework_2.algebraic_number_theory_minkowski
