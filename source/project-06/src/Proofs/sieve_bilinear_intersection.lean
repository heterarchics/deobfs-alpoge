import Proofs.sieve_filtration_weight_bounds
import Proofs.minkowski_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice flow_update separates_points_by_algebra_maps)
open bounded_height_framework.E.ultrafilter_data (nontrivial_weight_pair)
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

def basic_evaluation_property : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ),
  (∀ z (s t : partition_block dep → ℝ≥0) b, submodule_invariance (construct_submodule_family K z s t b)) ∧
  ∀ {α : Type} (U : α → uniform_submodule_family K dep) (x : boolean_formula α), (∀ i, submodule_invariance (U i)) → submodule_invariance (K := K) (dep := dep) fun P E => x.eval fun i => U i P E
def main_inequality_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.circuit_decomposition_def a.F (K.row_at_label (almost_commutes_with_matrix dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.scaled_lambda 50) 10 (K.Q ^ 10) →
  N * (K.weighted_sum_sieve_parameters_and_approximation a.canonical_lift_to_function (G.wt dep s t) - 3 * K.scaled_lambda 9 * K.lam * K.J) ≤ A.D y
def integer_step_existence_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (w : almost_commutes_with_matrix dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.circuit_decomposition_def a.F (K.row_at_label (almost_commutes_with_matrix dep)) w x (K.scaled_lambda 60) 100 1 →
  poly_resultant x.shift_by_neg_mean ≤ K.Q * K.lam → A.dual_weighted_def a.q a.Λ x ≤ 2 * K.scaled_lambda 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.scaled_lambda 4 ∧ -(K.scaled_lambda 4 * K.J) ≤ A.local_height a.q a.Λ (x.step l)
def nonempty_solution_set_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.Std → weighted_shape_condition K dep τ → Nonempty a.auxiliary_structure_auxiliary_submodule_constructions

def approximation_step_property_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (N c : ℕ) (z : ι → K.C → ℤ) (s t : partition_block dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  nontrivial_weight_pair s t → K.circuit_decomposition_def a.F (evaluate_z_on_dep K dep z) ((N : ℝ≥0) • G.wt dep s t) y (N * K.scaled_lambda 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.growth_bounds_and_global_properties (y.step l) (construct_submodule_family K z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def lattice_operations_closure : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : uniform_submodule_family K dep) (ϱ bound_3 : ℝ) (c c' : ℕ), a.growth_bounds_and_global_properties T U ϱ c →
  (ϱ ≤ bound_3 → c ≤ c' → a.growth_bounds_and_global_properties T U bound_3 c') ∧ (a.growth_bounds_and_global_properties T' U' bound_3 c' → c + c' ≤ K.Q ^ 9 →
    a.growth_bounds_and_global_properties (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.growth_bounds_and_global_properties (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def finite_evaluation_and_pair_bound : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → uniform_submodule_family K dep) (ϱ : ℝ) (c : ℕ) (x : boolean_formula α),
    x.holds_free_lattice_evaluation (fun i => a.growth_bounds_and_global_properties (f i) (U i) ϱ c) → expression_node_count x * (c + 1) ≤ K.Q ^ 9 →
    a.growth_bounds_and_global_properties (x.eval f) (fun P E => x.eval fun i => U i P E) (expression_node_count x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (expression_node_count x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : uniform_submodule_family K dep) (ϱ bound_3 : ℝ) (c c' : ℕ), a.growth_bounds_and_global_properties T U ϱ c → a.growth_bounds_and_global_properties T' U bound_3 c' → c + c' ≤ K.Q ^ 9 →
    valued_lattice.join_meet_val_diff T T' ≤ 2 * (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60)
def witness_construction_property_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, (∀ (g : exists_renaming_subgroup) z s t (l : ℤ), nontrivial_weight_pair s t → twisted_all_steps_in_complement (transformed_process g a.F) (canonical_choice (lift_z_with_pair K dep z) a.F) K.π →
    a.growth_bounds_and_global_properties (A.act_on_subgroup g ((V.x s t).step l)) (construct_submodule_family K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.growth_bounds_and_global_properties (A.act_on_subgroup g ((V.x s t).step l)) (construct_submodule_family K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.valid_encoding_structure_conditional_midpoint_protocol x → a.growth_bounds_and_global_properties (V.val x) (V.submodule_family_from_aux x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.growth_bounds_and_global_properties (V.val x) (construct_submodule_family K x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def evaluated_witness_bound : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, ∀ x : boolean_formula (G.step_data_transference_main dep (ι → K.C → ℤ)), x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → expression_node_count x ≤ K.Q →
  A.sub_module_closure_inductive (x.eval V.val) ∧ -A.degree_2 (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    K.S.algebraic_element_condition a.F ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def vanishing_coefficient_bound : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : boolean_formula (G.step_data_transference_main dep (ι → K.C → ℤ))), (∀ l, ω l ≤ 1) →
  (A.prime_subgroup a.q).atom_2 p = 0 → distance_bound_condition K a.q a.Λ a.F ω p → x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → expression_node_count x ≤ K.Q →
  A.local_height a.q p (x.eval V.val) ≤ K.J * inner_product_form (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (x.eval V.val)).shift_by_neg_mean (V.x 0 fun β => ω (G.partition_block.fst_2 β)).shift_by_neg_mean + K.scaled_lambda 3 * K.J
def step_approximation_property_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, ∀ t : partition_block dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.scaled_lambda 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : main_data_bundle K dep τ} (V : a.auxiliary_structure_auxiliary_submodule_constructions)
def evaluation_upper_bound_sieve_bilinear_intersection_axioms : Prop := ∀ z (x : boolean_formula (G.step_data_transference_main dep (ι → K.C → ℤ))), a.good_sequence_properties z → x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → expression_node_count x ≤ K.Q → a.evaluated_function z (x.eval V.val) ≤ K.scaled_lambda 2 * K.J
def evaluation_lower_bound_sieve_bilinear_intersection_axioms : Prop := ∀ z (x : G.step_data_transference_main dep (ι → K.C → ℤ)), a.good_sequence_properties z → a.valid_encoding_structure_conditional_midpoint_protocol x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ coefficient_factorization_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation x.y) → -(K.scaled_lambda 2 * K.J) ≤ a.evaluated_function z (V.val x)
def bilinear_form_bound_sieve_bilinear_intersection_axioms : Prop := ∀ (z : ι → K.C → ℤ) (l : ι) (u : A.computable_with_exp_bound) (G : ℕ) (g b : ℝ) (s : partition_block dep → ℝ≥0), a.good_sequence_properties z → dep l = 1 →
  K.val (z l) ≠ 0 → u ∣ K.val (z l) → local_height_weight (u ^ G) = G * local_height_weight u → g ≤ K.Q → G ≤ g * K.sig → g * K.sig ≤ G + 1 →
  (∀ β, s β = if bounded_height_framework.G.partition_block.fst_2 β = l then 1 else 0) →
  A.B.prime_sum_log_relation a.q (u ^ G) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.scaled_lambda 2 * K.J
def liouville_inequality_sieve_bilinear_intersection_axioms : Prop := ∀ (z : ι → K.C → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : boolean_formula (G.step_data_transference_main dep (ι → K.C → ℤ))), a.good_sequence_properties z → a.approximation_property_auxiliary_submodule_constructions ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → x'.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → expression_node_count x + expression_node_count x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.partition_block.fst_2 β), γ⟩ ≤ x'.eval V.val →
  A.B.prime_excluded_weighted_sum_group_action_invariance a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * valued_lattice.rel (x.eval V.val) (x'.eval V.val) -
    a.evaluated_function z (x.eval V.val) - a.evaluated_function 0 (x'.eval V.val) + K.scaled_lambda 2 * K.J
def simultaneous_approximation_property_sieve_bilinear_intersection_axioms : Prop := ∀ (𝒲 : List (boolean_formula (G.step_data_transference_main dep (ι → K.C → ℤ)))) (M : A.computable_with_exp_bound), (∀ x ∈ 𝒲, x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol) → (𝒲.map expression_node_count).sum ≤ K.Q → M ≠ 0 →
  local_height_weight M ≤ K.Q * K.J → ∀ M' : A.computable_with_exp_bound, M' ≠ 0 → log_house M' ≤ K.J → ∃ P ∈ K.S.W, P.1 ≠ a.q ∧ IsUnit (P.2 M) ∧ IsUnit (P.2 M') ∧
    ∃ E : zmod_equidistribution_main A n P (almost_commutes_with_matrix dep × K.C), uniform_random_variable (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |valued_lattice.val (x.eval V.val) -
      valued_lattice.val (x.eval fun i => construct_submodule_family K i.y i.s i.t (i.β * K.sig) P E)| ≤ expression_node_count x * (6 / (K.Q : ℝ) ^ 4)
end

def evaluation_bound_holds : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, evaluation_upper_bound_sieve_bilinear_intersection_axioms V
def evaluation_lower_bound_holds : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, evaluation_lower_bound_sieve_bilinear_intersection_axioms V
def bilinear_bound_holds : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, bilinear_form_bound_sieve_bilinear_intersection_axioms V
def Liouville : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, liouville_inequality_sieve_bilinear_intersection_axioms V
def reduction_map_structure : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ V : a.auxiliary_structure_auxiliary_submodule_constructions, simultaneous_approximation_property_sieve_bilinear_intersection_axioms V

def bounded_coefficient_list_exists : Prop := ∀ {A : masking_structure} (T : problem_data) (K : growth_data_sorting_network_permutation_bounds A T.n) (s : module_map_teichmuller.ultrafilter_data) (m : ℕ),
  E.local_field_graph_evaluation.wellformedness_conditions T s m → K.Q = 100 * m ^ 3 → weighted_shape_condition K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧ Fintype.card T.ι ≤ K.Q ∧
    (∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) ∧
    ∃ decode_dyadic_level : List T.V, decode_dyadic_level.length ≤ K.Q ∧ (∀ r ∈ T.rules, r.z ∈ decode_dyadic_level) ∧
      ∀ x ∈ E.local_field_graph_evaluation.feasible_set_def T s, x.holds_free_lattice_evaluation fun i => i.y.1 ∈ decode_dyadic_level
structure factorization_structure {A : masking_structure} {T : problem_data} {K : growth_data_sorting_network_permutation_bounds A T.n} (a : main_data_bundle K T.dep T.τ) (decode_dyadic_level : List T.V) (y : T.V → T.ι → A.computable_with_exp_bound)
    (e : T.V → T.ι → ℕ) (m₀ : A.computable_with_exp_bound) (c : T.V → T.ι → K.C → ℤ) : Prop where
  ne : m₀ ≠ 0 ∧ log_house m₀ ≤ K.J
  le : ∀ v l, e v l ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l
  adm : ∀ v, a.good_sequence_properties (c v)
  zero : ∀ v l, y v l = 0 → c v l = 0
  small : ∀ v ∈ T.small, coefficient_factorization_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation (c v)
  val : ∀ v ∈ decode_dyadic_level, ∀ l, K.val (c v l) = m₀ * ((a.q : ℕ) : A.computable_with_exp_bound) ^ (a.algebraic_structure_data_centralizer_adjoin_approximation l - e v l) * y v l
def factorization_exists : Prop := ∀ {A : masking_structure} (T : problem_data) {K : growth_data_sorting_network_permutation_bounds A T.n} (a : main_data_bundle K T.dep T.τ) (Q' : ℕ) (M : A.computable_with_exp_bound)
  (decode_dyadic_level : List T.V) (y : T.V → T.ι → A.computable_with_exp_bound) (e : T.V → T.ι → ℕ), K.Std → K.Q ^ 13 ≤ Q' → decode_dyadic_level.length ≤ K.Q →
  Fintype.card T.ι ≤ K.Q → admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e → ∃ m₀ c, factorization_structure a decode_dyadic_level y e m₀ c
def evaluation_preservation : Prop := ∀ {A : masking_structure} (T : problem_data) {K : growth_data_sorting_network_permutation_bounds A T.n} (a : main_data_bundle K T.dep T.τ) (V : a.auxiliary_structure_auxiliary_submodule_constructions)
  (s : module_map_teichmuller.ultrafilter_data) (m Q' : ℕ) (M m₀ : A.computable_with_exp_bound) (decode_dyadic_level : List T.V) (y : T.V → T.ι → A.computable_with_exp_bound) (e : T.V → T.ι → ℕ)
  (c : T.V → T.ι → K.C → ℤ), K.parameter_constraints_scaled_element_existence → E.local_field_graph_evaluation.wellformedness_conditions T s m → rules_have_short_pl T → K.Q = 100 * m ^ 3 → M ≠ 0 → divisor_height_bound_sieve_bilinear_intersection_axioms K a.q M →
  admissible_data_algebraic_number_theory_minkowski T Q' K.J a.q M y e → (∀ r ∈ T.rules, r.z ∈ decode_dyadic_level ∧ a.approximation_property_auxiliary_submodule_constructions r.ω) → factorization_structure a decode_dyadic_level y e m₀ c → evaluation_upper_bound_sieve_bilinear_intersection_axioms V → evaluation_lower_bound_sieve_bilinear_intersection_axioms V →
  bilinear_form_bound_sieve_bilinear_intersection_axioms V → liouville_inequality_sieve_bilinear_intersection_axioms V → ∃ L : E.local_field_graph_evaluation.local_field_structure T s m (fun v l => local_height_weight (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : boolean_formula (E.local_field_graph_evaluation.tale_point_data T), valued_lattice.val (x.eval L.val) =
      valued_lattice.val ((x.map (G.step_data_transference_main.map fun v : E.local_field_graph_evaluation.tree_truncation_data T => c v.1)).eval V.val)
def matrix_unit_factorization : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (P : A.pair_type_of_A_F)
  (E : zmod_equidistribution_main A n P (almost_commutes_with_matrix dep × K.C)) (u : ι → witt_vector_over_Zp P.1), P ∈ K.S.W → uniform_random_variable (fun ω α => E α ω) → (∀ l, IsUnit (u l)) →
  ∃ w : almost_commutes_with_matrix dep → almost_commutes_with_matrix dep × K.C → witt_vector_over_Zp P.1, matrix_submodule_retraction (Matrix.of w) ∧ ∀ (z : ι → K.C → ℤ) (y : ι → witt_vector_over_Zp P.1) s t b,
    (∀ l, u l * y l = P.2 (K.val (z l))) → step_map_x (K.S.ξ P.1) E w K.sig ⟨y, s, t, b⟩ = construct_submodule_family K z s t (b * K.sig) P E
def cubic_bound_implication : Prop := ∀ {A : masking_structure} (T : problem_data) (K : growth_data_sorting_network_permutation_bounds A T.n) (s : module_map_teichmuller.ultrafilter_data) (m Q' : ℕ), K.Std →
  E.local_field_graph_evaluation.wellformedness_conditions T s m → rules_have_short_pl T → K.Q = 100 * m ^ 3 → K.Q ^ 13 ≤ Q' → number_field_approximation_algebraic_number_theory_minkowski A.F T s m Q' K.J

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
