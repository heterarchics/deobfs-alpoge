import Proofs.dependency_approximation_bounds
import Proofs.extended_graph_flag

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block seminorm_structure)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

def localization_shift_property : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : chain_threshold_structure d n) {dep : ι → ℕ}
  (F : seminorm_structure dep → integer_valued_function) (z : ι → ℤ) (g : exists_renaming_subgroup) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → bounded_prime_predicate (transformed_process g F) (G.apply_group_element_at_index dep z F) p' →
  ultraproduct_transfer_framework.algebraic_element_condition S F y e (p + p') m → ultraproduct_transfer_framework.algebraic_element_condition S F (g⁻¹ • y) e p m
def matrix_unit_factorization : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ)
  (E : seminorm_structure dep → saturation_set → ZMod N), IsUnit (q : ZMod N) →
  (proper_analytic_action_data (fun ω α => E α ω) → proper_analytic_action_data fun ω α => modified_evaluation_map q algebraic_structure_data_centralizer_adjoin_approximation z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation l * y l = z l) → G.apply_group_element_at_index dep y (modified_evaluation_map q algebraic_structure_data_centralizer_adjoin_approximation 0 E) = modified_evaluation_map q algebraic_structure_data_centralizer_adjoin_approximation z E
def basic_evaluation_property : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), (∀ z s t b, a.submodule_invariance (a.construct_submodule_family z s t b)) ∧
  ∀ {α : Type} (U : α → uniform_submodule_family A n (seminorm_structure dep)) (x : boolean_formula α), (∀ i, a.submodule_invariance (U i)) → a.submodule_invariance fun P E => x.eval fun i => U i P E
def main_inequality_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.lie_algebra_data a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.scaled_lambda 50) 10 (K.Q ^ 10) →
  N * (K.weighted_sum_sieve_parameters_and_approximation a.canonical_lift_to_function (G.wt dep s t) - 3 * K.scaled_lambda 9 * K.lam * K.J) ≤ d.D y
def integer_step_existence_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (w : seminorm_structure dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.lie_algebra_data a.F w x (K.scaled_lambda 60) 100 1 →
  p_adic_norm_formula x.is_rat_of ≤ K.Q * K.lam → dual_weighted_def d a.q a.Λ x ≤ 2 * K.scaled_lambda 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.scaled_lambda 4 ∧ -(K.scaled_lambda 4 * K.J) ≤ epsilon_lift d a.q a.Λ (x.step l)
def nonempty_solution_set_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.Std → CoefficientData K dep τ → Nonempty a.auxiliary_structure_auxiliary_submodule_constructions

def approximation_step_property_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  nontrivial_weight_pair s t → K.lie_algebra_data (G.apply_group_element_at_index dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.scaled_lambda 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.growth_bounds_and_global_properties (y.step l) (a.construct_submodule_family z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def lattice_operations_closure : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : uniform_submodule_family A n (seminorm_structure dep)) (ϱ bound_3 : ℝ) (c c' : ℕ), a.growth_bounds_and_global_properties T U ϱ c →
  (ϱ ≤ bound_3 → c ≤ c' → a.growth_bounds_and_global_properties T U bound_3 c') ∧ (a.growth_bounds_and_global_properties T' U' bound_3 c' → c + c' ≤ K.Q ^ 9 →
    a.growth_bounds_and_global_properties (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.growth_bounds_and_global_properties (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def finite_evaluation_and_pair_bound : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → uniform_submodule_family A n (seminorm_structure dep)) (ϱ : ℝ) (c : ℕ) (x : boolean_formula α),
    x.holds_free_lattice_evaluation (fun i => a.growth_bounds_and_global_properties (f i) (U i) ϱ c) → expression_node_count x * (c + 1) ≤ K.Q ^ 9 →
    a.growth_bounds_and_global_properties (x.eval f) (fun P E => x.eval fun i => U i P E) (expression_node_count x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (expression_node_count x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : uniform_submodule_family A n (seminorm_structure dep)) (ϱ bound_3 : ℝ) (c c' : ℕ), a.growth_bounds_and_global_properties T U ϱ c → a.growth_bounds_and_global_properties T' U bound_3 c' → c + c' ≤ K.Q ^ 9 →
    valued_lattice.D1_lt_d T T' ≤ 2 * (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60)
def witness_construction_property_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, (∀ (g : exists_renaming_subgroup) z s t (l : ℤ), nontrivial_weight_pair s t → bounded_prime_predicate (transformed_process g a.F) (G.apply_group_element_at_index dep z a.F) K.π →
    a.growth_bounds_and_global_properties (act_on_subgroup A g ((V.x s t).step l)) (a.construct_submodule_family z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.growth_bounds_and_global_properties (act_on_subgroup A g ((V.x s t).step l)) (a.construct_submodule_family 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.base_change_data x → a.growth_bounds_and_global_properties (V.val x) (V.submodule_family_from_aux x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.growth_bounds_and_global_properties (V.val x) (a.construct_submodule_family x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def evaluated_witness_bound : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, ∀ x : boolean_formula (G.step_data_transference_main dep (ι → ℤ)), x.holds_free_lattice_evaluation a.base_change_data → expression_node_count x ≤ K.Q →
  A.sub_module_closure_inductive (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    ultraproduct_transfer_framework.algebraic_element_condition K.S a.F ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.lift_equiv (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def vanishing_coefficient_bound : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : boolean_formula (G.step_data_transference_main dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).atom_2 p = 0 → distance_bound_condition K a.q a.Λ a.F ω p → x.holds_free_lattice_evaluation a.base_change_data → expression_node_count x ≤ K.Q →
  epsilon_lift d a.q p (x.eval V.val) ≤ K.J * fin_sum_inclusion (step_function_structure_entropy_decomposition_determinant.lift_equiv (x.eval V.val)).is_rat_of (V.x 0 fun β => ω (G.partition_block.b_matrix_equality_from_gamma β)).is_rat_of + K.scaled_lambda 3 * K.J
def step_approximation_property_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, ∀ t : partition_block dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.scaled_lambda 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : main_data_bundle K dep τ} (V : a.auxiliary_structure_auxiliary_submodule_constructions)
def evaluation_upper_bound_sieve_bilinear_intersection_axioms : Prop := ∀ z (x : boolean_formula (G.step_data_transference_main dep (ι → ℤ))), a.good_sequence_properties z → x.holds_free_lattice_evaluation a.base_change_data → expression_node_count x ≤ K.Q → a.evaluated_function z (x.eval V.val) ≤ K.scaled_lambda 2 * K.J
def evaluation_lower_bound_sieve_bilinear_intersection_axioms : Prop := ∀ z (x : G.step_data_transference_main dep (ι → ℤ)), a.good_sequence_properties z → a.base_change_data x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ coefficient_factorization_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation x.y) → -(K.scaled_lambda 2 * K.J) ≤ a.evaluated_function z (V.val x)
def bilinear_form_bound_sieve_bilinear_intersection_axioms : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : partition_block dep → ℝ≥0), a.good_sequence_properties z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.partition_block.b_matrix_equality_from_gamma β = l then 1 else 0) →
  relation_path_of_length.truncated_log_weighted_sum A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.scaled_lambda 2 * K.J
def liouville_inequality_sieve_bilinear_intersection_axioms : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : boolean_formula (G.step_data_transference_main dep (ι → ℤ))), a.good_sequence_properties z → a.approximation_property_auxiliary_submodule_constructions ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.holds_free_lattice_evaluation a.base_change_data → x'.holds_free_lattice_evaluation a.base_change_data → expression_node_count x + expression_node_count x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.partition_block.b_matrix_equality_from_gamma β), γ⟩ ≤ x'.eval V.val →
  prime_excluded_weighted_sum_group_action_invariance A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * valued_lattice.rel (x.eval V.val) (x'.eval V.val) -
    a.evaluated_function z (x.eval V.val) - a.evaluated_function 0 (x'.eval V.val) + K.scaled_lambda 2 * K.J
def simultaneous_approximation_property_sieve_bilinear_intersection_axioms : Prop := ∀ (𝒲 : List (boolean_formula (G.step_data_transference_main dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.holds_free_lattice_evaluation a.base_change_data) → (𝒲.map expression_node_count).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : seminorm_structure dep → saturation_set → ZMod ((P : ℕ) ^ n), proper_analytic_action_data (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |valued_lattice.val (x.eval V.val) -
      valued_lattice.val (x.eval fun i => a.construct_submodule_family i.y i.s i.t (i.β * K.sig) P E)| ≤ expression_node_count x * (6 / (K.Q : ℝ) ^ 4)
end

def evaluation_bound_holds : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, evaluation_upper_bound_sieve_bilinear_intersection_axioms V
def evaluation_lower_bound_holds : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, evaluation_lower_bound_sieve_bilinear_intersection_axioms V
def bilinear_bound_holds : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.Std → CoefficientData K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, bilinear_form_bound_sieve_bilinear_intersection_axioms V
def Liouville : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, liouville_inequality_sieve_bilinear_intersection_axioms V
def reduction_map_structure : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, simultaneous_approximation_property_sieve_bilinear_intersection_axioms V

def index_zero_index_type_constructors_3 {ι V : Type} (q : ℕ) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (algebraic_structure_data_centralizer_adjoin_approximation l - e v l)
def bounded_coefficient_list_exists : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} (T : problem_data) (K : growth_data_sorting_network_permutation_bounds d T.n) (s : module_map_teichmuller.sieve_parameter_context) (m : ℕ),
  local_field_graph_evaluation.lie_submodule_congruence_data T s m → K.Q = 100 * m ^ 3 → CoefficientData K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def factorization_exists : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} (T : problem_data) {K : growth_data_sorting_network_permutation_bounds d T.n} (a : main_data_bundle K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.parameter_constraints_scaled_element_existence → K.Q ^ 12 ≤ Q' → admissible_data_approximation_framework_2 T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l) ∧ (∀ v, a.good_sequence_properties (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v)) ∧ index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e T.o = 0 ∧
    ∀ v ∈ T.small, coefficient_factorization_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation (index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v)
def evaluation_preservation : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} (T : problem_data) {K : growth_data_sorting_network_permutation_bounds d T.n} (a : main_data_bundle K T.dep T.τ) (V : a.auxiliary_structure_auxiliary_submodule_constructions)
  (s : module_map_teichmuller.sieve_parameter_context) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.parameter_constraints_scaled_element_existence → local_field_graph_evaluation.lie_submodule_congruence_data T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → admissible_data_approximation_framework_2 T Q' K.J a.q y e → (∀ r ∈ T.rules, a.approximation_property_auxiliary_submodule_constructions r.ω) → evaluation_upper_bound_sieve_bilinear_intersection_axioms V → evaluation_lower_bound_sieve_bilinear_intersection_axioms V → bilinear_form_bound_sieve_bilinear_intersection_axioms V → liouville_inequality_sieve_bilinear_intersection_axioms V →
  ∃ L : local_field_graph_evaluation.local_field_structure T s m (fun v l => one_le_pow_2 (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : boolean_formula (local_field_graph_evaluation.shift_le_x T), valued_lattice.val (x.eval L.val) =
      valued_lattice.val ((x.map (G.step_data_transference_main.map fun v : local_field_graph_evaluation.triplet_structure T => index_zero_index_type_constructors_3 a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v.1)).eval V.val)
def cubic_bound_implication : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} (T : problem_data) (K : growth_data_sorting_network_permutation_bounds d T.n) (s : module_map_teichmuller.sieve_parameter_context) (m Q' : ℕ), K.Std →
  local_field_graph_evaluation.lie_submodule_congruence_data T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → local_field_graph_evaluation.main_sieve_existence_local_field_graph_evaluation T s m Q' K.J

end bounded_height_framework.E.sieve_parameter_context
