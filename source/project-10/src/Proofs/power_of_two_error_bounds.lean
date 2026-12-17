import Proofs.diophantine_complexity_bounds_2
import Proofs.tower_height_recursive_bound
import Proofs.extended_graph_flag

namespace bounded_height_framework.power_of_two_bounds_2
def auxiliary_bound_param (b : ℕ) : ℕ := 2 * Nat.sqrt (Nat.log 2 (6 * b) + 1) + 3
def error_bound_expression_power_of_two_bounds (c n E : ℕ) : ℕ := 4 * 2 ^ (c * (Nat.log 2 n + 2) * n ^ 2 * auxiliary_bound_param (c * n) ^ 2) *
  (128 * n ^ 3 * auxiliary_bound_param (c * n) ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n)
def scaled_argument_function (L : ℕ → ℕ → ℕ) (c n E k : ℕ) : ℕ := L n ((k + 1) * error_bound_expression_power_of_two_bounds c n E ^ 2)
def power_bound_expression (s k : ℕ) : ℕ := (2 * k + 2) ^ (4 * s + 12)
def bounding_function_f (F : ℕ → ℕ → ℕ → ℕ → ℕ) (a s n k : ℕ) : ℕ :=
  (F ((2 * s + 3) * a) n (power_bound_expression s k) (adelic_transcendence_setup.tower_exponent_fn a s n k) + 1) * adelic_transcendence_setup.tower_exponent_fn a s n k
def base_5ary_function (L : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ := adelic_transcendence_setup.aux_func_b (bounding_function_f (scaled_argument_function L))
end bounded_height_framework.power_of_two_bounds_2

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions E
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (computable_with_exp_bound filtration_submodule_graded_ideal_witt_constructions weight_lt_submodule_graded_ideal_witt_constructions_2 comap_submodule_graded_ideal_witt_constructions indicator_function_graded_ideal_witt_constructions int_to_witt_vector ev)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section evaluation_continuity_factorization
variable {ι V : Type}
def update_at_point (w : V) (ws : List V) (T : Finset ι) (x : ℝ) : boolean_formula (move_type ι V) :=
  .supList (.atom (.t w T x)) (ws.map fun v => .atom (.t v T x))
def affine_interpolation_map (e : ℝ) : move_type ι V → move_type ι V
  | .t z T θ => .t z T ((1 - e) * θ - e)
  | .c ω γ => .c ω ((1 - e) * γ + e)
def threshold_predicate (x : ℝ) : move_type ι V → Prop
  | .t _ _ θ => x ≤ θ
  | .c _ _ => True
def evaluated_atom (fin_prod_embedding : V → ℝ) (r : rule_2 ι V) : boolean_formula (move_type ι V) := .atom (.t r.z r.T (fin_prod_embedding r.z))

structure distance_structure_power_of_two_bounds [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N e : ℝ) (k : ℕ)
    (y : V → ι → ℤ) (len : boolean_formula (move_type ι V) → boolean_formula (move_type ι V) → ℝ) : Prop where
  nonneg : ∀ x x', 0 ≤ len x x'
  triangle : ∀ x x' x'', len x x'' ≤ len x x' + len x' x''
  inf_le : ∀ x x' x'', len x (x' ⊓ x'') ≤ len x x' + len x x''
  upper : ∀ (z w : V) (ws : List V) (T T' : Finset ι) (a c : ℝ), T.Nonempty → T ⊆ T' →
    (∀ F ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((1 + 3 * e) * N),
      (∀ v ∈ w :: ws, F ∈ comap_submodule_graded_ideal_witt_constructions dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (int_to_witt_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y v)) (indicator_function_graded_ideal_witt_constructions T) ((c - a - 2 * e) * N)) →
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep (int_to_witt_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y z)) F = 0) →
    len (.atom (.t z T' a)) (update_at_point w ws T c) ≤ 1 / k
  lower : ∀ (z : V) (T : Finset ι) (a : ℝ) (K : boolean_formula (move_type ι V)) (F : computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep), T.Nonempty → 3 * e ≤ a →
    K.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k) → expression_node_count K ≤ k → ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) dep (int_to_witt_vector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (y z)) F ≠ 0 →
    (∀ G ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (3 * e * N), ∃ h : F * G ∈ filtration_submodule_graded_ideal_witt_constructions p dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N,
      (⟨F * G, h⟩ : filtration_submodule_graded_ideal_witt_constructions p dep (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) N) ∈ hilbert_nullstellensatz_core.submodule_from_lattice p dep N y K) →
    1 ≤ len (.atom (.t z T a)) K
end evaluation_continuity_factorization

def unitary_approximation_setup (F : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n c E : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ c → 4 ≤ E → ∃ s : scale_params, s.A ≤ F c n E ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ F c n E * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W n) (σ : ℝ)
      (X : G.is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) {V : Type} (y : V → ι → ℤ) (k : ℕ), 0 < k →
      module_map_teichmuller.global_zeta_properties ζ (σ ^ 2) → probabilistic_independence_bounds.uniform_random_variable (fun ω α => X α ω) → ((k + 1) * F c n E ^ 2 : ℕ) ≤ σ → σ ^ 3 ≤ p →
      distance_structure_power_of_two_bounds p dep ((1 - 1 / E) * (s.N * σ)) (1 / E) k y fun x x' => F c n E *
        valued_lattice.rel (G.eval_mod_p s ζ X σ y (x.map (affine_interpolation_map (1 / E)))) (G.eval_mod_p s ζ X σ y (x'.map (affine_interpolation_map (1 / E))))

section property_transfer_structure
variable (T : problem_data) (fin_prod_embedding : T.V → ℝ)
def rule_satisfaction_bound (len : boolean_formula (move_type T.ι T.V) → boolean_formula (move_type T.ι T.V) → ℝ) (dp : T.V → T.ι → ℝ) (u η : ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ - u) * len (evaluated_atom fin_prod_embedding r) (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len (evaluated_atom fin_prod_embedding r) f.P + len (evaluated_atom fin_prod_embedding r) (.atom (.t r.z {f.ϖ} r.θ)))).sum + η
def prime_existence_property_power_of_two_bounds (s : scale_params) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → negation_vector M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, admissible_data_approximation_framework_2 T Q J q y e → ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : greedy_basis_inductive W T.n)
      (σ : ℝ) (X : G.is_norm_on_R2 T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ module_map_teichmuller.global_zeta_properties ζ (σ ^ 2) ∧
      probabilistic_independence_bounds.uniform_random_variable (fun ω α => X α ω) ∧ m ≤ σ ∧ σ ^ 3 ≤ p ∧
      ∀ y', (∀ v, congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
        rule_satisfaction_bound T fin_prod_embedding (fun x x' => valued_lattice.rel (G.eval_mod_p s ζ X σ y' x) (G.eval_mod_p s ζ X σ y' x'))
          (fun v l => negation_vector (y v l) / J) 0 (1 / m)
def prime_avoidance_condition_power_of_two_bounds_2 (e : ℝ) (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ M : ℤ, M ≠ 0 → negation_vector M ≤ T.k * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y a, admissible_data_approximation_framework_2 T Q J q y a → ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ q * M ∧ T.k < p ∧ T.k ≤ N ∧
      N ^ 3 ≤ p ∧ ∀ y', (∀ v, congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (a v) (y' v)) → ∃ len,
        distance_structure_power_of_two_bounds p T.dep N e T.k y' len ∧ rule_satisfaction_bound T fin_prod_embedding len (fun v l => negation_vector (y v l) / J) (2 * e) (1 / T.k)
def rule_bound_condition (e : ℝ) : Prop :=
  ∀ r ∈ T.rules, 2 * e ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k ∧ 2 * e ≤ r.θ ∧ (r.K T.o).holds_free_lattice_evaluation (threshold_predicate (2 * e))
end property_transfer_structure

def bound_function_property (L : ℕ → ℕ → ℕ) : Prop := ∀ (T : problem_data) (fin_prod_embedding : T.V → ℝ) (s : scale_params) (m : ℕ) (J : ℝ),
  local_field_graph_evaluation.wellformedness_conditions T s m → (∀ r ∈ T.rules, 0 ≤ fin_prod_embedding r.z ∧ fin_prod_embedding r.z ≤ T.k) → L T.n m ≤ J → prime_existence_property_power_of_two_bounds T fin_prod_embedding s m (L T.n m) J
def single_type_ramsey_bound (F : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (T : problem_data) (fin_prod_embedding : T.V → ℝ) (c E : ℕ), T.problem_valid →
  (∀ l, T.τ l ≤ 1) → Fintype.card T.ι ≤ c → 4 ≤ E → rule_bound_condition T fin_prod_embedding (1 / E) →
  prime_avoidance_condition_power_of_two_bounds_2 T fin_prod_embedding (1 / E) (F c T.n E T.k) (F c T.n E T.k)

def main_implication_bound : Prop := eventually_rat_approximation_pow4.main_existence_statement_growth_bounds_diophantine → bound_function_property eventually_rat_approximation_pow4.base_growth_function
def main_implication_five_arg : Prop := unitary_approximation_setup error_bound_expression_power_of_two_bounds → ∀ L, bound_function_property L → single_type_ramsey_bound (scaled_argument_function L)
def main_implication_final : Prop :=
  weighted_degree_support.auxiliary_vanishing_condition_B weighted_degree_support.bound_d_n_M → ∀ F, single_type_ramsey_bound F → adelic_transcendence_setup.multi_type_ramsey_bound multivariate_polynomial_vanishing_approximation_framework (bounding_function_f F)
def depth_bound_estimate : Prop := adelic_transcendence_setup.size_exponential_bound → ∀ (L : ℕ → ℕ → ℕ) (K j : ℕ), 2 ≤ j → 1 ≤ K →
  (∀ m, 2 ^ (adelic_transcendence_setup.depth j + 1) ^ 2 ≤ m → L (adelic_transcendence_setup.depth j + 1) m ≤ m ^ K) →
  adelic_transcendence_setup.eval_with_offset (base_5ary_function L) j ≤ 2 ^ (2 ^ 28 * j ^ 2 * (j + 300) * (adelic_transcendence_setup.depth j + 1) ^ 2 * K)

end bounded_height_framework.power_of_two_bounds_2
