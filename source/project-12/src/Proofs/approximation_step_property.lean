import Proofs.dependency_approximation_bounds
import Proofs.extended_graph_flag

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block solution_structure_valuation_derivation_core)
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

def localization_shift_property : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (S : chain_threshold_structure d n) {dep : ι → ℕ}
  (F : solution_structure_valuation_derivation_core dep → integer_valued_function) (z : ι → ℤ) (g : mem_gauss_valuation_set) (y : A.M.F) (e p p' m : ℝ), (∀ α, Loc (F α)) → twisted_all_steps_in_complement (transformed_process g F) (G.step_update dep z F) p' →
  ultraproduct_transfer_framework.uniform_independent_approximation S F y e (p + p') m → ultraproduct_transfer_framework.uniform_independent_approximation S F (g⁻¹ • y) e p m
def existence_of_Z : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (N q : ℕ) [NeZero N] (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ)
  (E : solution_structure_valuation_derivation_core dep → product_finite_type → ZMod N), IsUnit (q : ZMod N) →
  (uniform_random_variable (fun ω α => E α ω) → uniform_random_variable fun ω α => modified_evaluation_map q algebraic_structure_data_centralizer_adjoin_approximation z E α ω) ∧
  ∀ y : ι → ZMod N, (∀ l, (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation l * y l = z l) → G.step_update dep y (modified_evaluation_map q algebraic_structure_data_centralizer_adjoin_approximation 0 E) = modified_evaluation_map q algebraic_structure_data_centralizer_adjoin_approximation z E
def admissibility_closure_property : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), (∀ z s t b, a.galois_invariance_condition (a.weighted_subvariety_family z s t b)) ∧
  ∀ {α : Type} (U : α → uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep)) (x : boolean_formula α), (∀ i, a.galois_invariance_condition (U i)) → a.galois_invariance_condition fun P E => x.eval fun i => U i P E
def scaled_bound_inequality_main_implication_chain_2 : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.circuit_decomposition_def a.F ((N : ℝ≥0) • G.wt dep s t) y (N * K.scaled_lambda 50) 10 (K.Q ^ 10) →
  N * (K.degree_weight_finsupp a.canonical_lift_to_function (G.wt dep s t) - 3 * K.scaled_lambda 9 * K.lam * K.J) ≤ d.D y
def integer_step_existence_main_implication_chain_2 : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ (w : solution_structure_valuation_derivation_core dep × Fin n → ℝ≥0) (x : A.M.F) (b : ℝ), K.circuit_decomposition_def a.F w x (K.scaled_lambda 60) 100 1 →
  norm_from_origin x.shift_by_neg_mean ≤ K.Q * K.lam → dual_weighted_def d a.q a.Λ x ≤ 2 * K.scaled_lambda 9 * K.lam * K.J →
  ∃ l : ℤ, b ≤ l ∧ l ≤ b + 2 * K.scaled_lambda 4 ∧ -(K.scaled_lambda 4 * K.J) ≤ product_over_j d a.q a.Λ (x.step l)
def standard_nonempty_property : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.Std → valid_index_config K dep τ → Nonempty a.auxiliary_construction_data

def approximation_step_property_main_implication_chain_2 : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ (N c : ℕ) (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (y : A.M.F) (l : ℤ) (b h : ℝ), 0 < N →
  nontrivial_weight_pair s t → K.circuit_decomposition_def (G.step_update dep z a.F) ((N : ℝ≥0) • G.wt dep s t) y (N * K.scaled_lambda 52) 90 c → |(l : ℝ) / N - b| ≤ h →
  a.growth_bounds_and_global_properties (y.step l) (a.weighted_subvariety_family z s t b) (1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam) (c + 2)
def condition_approx_monotone_and_union : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ (T T' : A.M.Sub Unit) (U U' : uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep)) (ϱ bound_3 : ℝ) (c c' : ℕ), a.growth_bounds_and_global_properties T U ϱ c →
  (ϱ ≤ bound_3 → c ≤ c' → a.growth_bounds_and_global_properties T U bound_3 c') ∧ (a.growth_bounds_and_global_properties T' U' bound_3 c' → c + c' ≤ K.Q ^ 9 →
    a.growth_bounds_and_global_properties (T ⊔ T') (fun P E => U P E ⊔ U' P E) (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1) ∧
    a.growth_bounds_and_global_properties (T ⊓ T') (fun P E => U P E ⊓ U' P E) (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60) (c + c' + 1))
def polynomial_approximation_monotonicity : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → (∀ {α : Type} (f : α → A.M.Sub Unit) (U : α → uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep)) (ϱ : ℝ) (c : ℕ) (x : boolean_formula α),
    x.holds_free_lattice_evaluation (fun i => a.growth_bounds_and_global_properties (f i) (U i) ϱ c) → expression_node_count x * (c + 1) ≤ K.Q ^ 9 →
    a.growth_bounds_and_global_properties (x.eval f) (fun P E => x.eval fun i => U i P E) (expression_node_count x * (ϱ + 1 / (K.Q : ℝ) ^ 60)) (expression_node_count x * (c + 1))) ∧
  ∀ (T T' : A.M.Sub Unit) (U : uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep)) (ϱ bound_3 : ℝ) (c c' : ℕ), a.growth_bounds_and_global_properties T U ϱ c → a.growth_bounds_and_global_properties T' U bound_3 c' → c + c' ≤ K.Q ^ 9 →
    valued_lattice.join_meet_val_diff T T' ≤ 2 * (ϱ + bound_3 + 1 / (K.Q : ℝ) ^ 60)
def condition_step_and_val_approximation : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ V : a.auxiliary_construction_data, (∀ (g : mem_gauss_valuation_set) z s t (l : ℤ), nontrivial_weight_pair s t → twisted_all_steps_in_complement (transformed_process g a.F) (G.step_update dep z a.F) K.π →
    a.growth_bounds_and_global_properties (witt_vector_main_existence A g ((V.x s t).step l)) (a.weighted_subvariety_family z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    (s ≤ t → a.growth_bounds_and_global_properties (witt_vector_main_existence A g ((V.x s t).step l)) (a.weighted_subvariety_family 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3)) ∧
  ∀ x, a.valid_encoding_structure_conditional_midpoint_protocol x → a.growth_bounds_and_global_properties (V.val x) (V.setoid_ker_on_subset x) (1 / (K.Q : ℝ) ^ 32) 3 ∧
    a.growth_bounds_and_global_properties (V.val x) (a.weighted_subvariety_family x.y x.s x.t (x.β * K.sig)) (5 / (K.Q : ℝ) ^ 4) 3
def fixed_point_invariance_and_decay_bound : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ V : a.auxiliary_construction_data, ∀ x : boolean_formula (G.step_data_transference_main dep (ι → ℤ)), x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → expression_node_count x ≤ K.Q →
  A.sub_module_closure_inductive (x.eval V.val) ∧ -d.deg (x.eval V.val) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧ ∀ N : ℕ,
    ultraproduct_transfer_framework.uniform_independent_approximation K.S a.F ((N : ℝ≥0) • step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval V.val)) (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
def condition_vanishing_derivative_bound : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ V : a.auxiliary_construction_data, ∀ (ω : ι → ℝ≥0) (p : A.X a.q) (x : boolean_formula (G.step_data_transference_main dep (ι → ℤ))), (∀ l, ω l ≤ 1) →
  (A.pl a.q).atom_2 p = 0 → optimality_condition K a.q a.Λ a.F ω p → x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → expression_node_count x ≤ K.Q →
  product_over_j d a.q p (x.eval V.val) ≤ K.J * inner_product_form (step_function_structure_entropy_decomposition_determinant.ite_one_zero (x.eval V.val)).shift_by_neg_mean (V.x 0 fun β => ω (G.partition_block.fst_2 β)).shift_by_neg_mean + K.scaled_lambda 3 * K.J
def pair_withbot : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ V : a.auxiliary_construction_data, ∀ t : partition_block dep → ℝ≥0, (∀ β, t β ≤ 1) → ∃ x' : A.M.F, dist (V.x 0 t) x' ≤ K.scaled_lambda 10 ∧
  ∀ S : A.M.Sub Unit, (∀ β, S ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ x'.step 0

section
variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  {a : main_data_bundle K dep τ} (V : a.auxiliary_construction_data)
def condition_linear_form_upper_bound : Prop := ∀ z (x : boolean_formula (G.step_data_transference_main dep (ι → ℤ))), a.good_sequence_properties z → x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → expression_node_count x ≤ K.Q → a.relation_val z (x.eval V.val) ≤ K.scaled_lambda 2 * K.J
def condition_linear_form_lower_bound : Prop := ∀ z (x : G.step_data_transference_main dep (ι → ℤ)), a.good_sequence_properties z → a.valid_encoding_structure_conditional_midpoint_protocol x →
  x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ coefficient_factorization_main_implication_chain_2 K a.q a.algebraic_structure_data_centralizer_adjoin_approximation x.y) → -(K.scaled_lambda 2 * K.J) ≤ a.relation_val z (V.val x)
def condition_divisibility_step_bound : Prop := ∀ (z : ι → ℤ) (l : ι) (u : ℕ) (g b : ℝ) (s : partition_block dep → ℝ≥0), a.good_sequence_properties z → dep l = 1 → 0 < z l → (u : ℤ) ∣ z l →
  0 ≤ g → g ≤ K.Q → (∀ β, s β = if G.partition_block.fst_2 β = l then 1 else 0) →
  step_function_submodule_bounds.truncated_log_weighted_sum A u (g * K.sig) (V.val ⟨z, s, 0, b⟩) (V.val ⟨0, s, 0, b - g⟩) ≤ 3 * K.scaled_lambda 2 * K.J
def condition_liouville_inequality : Prop := ∀ (z : ι → ℤ) (ω : ι → ℝ≥0) (γ : ℝ) (x x' : boolean_formula (G.step_data_transference_main dep (ι → ℤ))), a.good_sequence_properties z → a.good_weight_condition ω →
  (∀ l, ω l ≤ 1) → (∀ l, ω l ≠ τ l → z l = 0) → x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → x'.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol → expression_node_count x + expression_node_count x' ≤ K.Q →
  (∀ β, x.eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩) →
  (x.eval V.val ⊔ x'.eval V.val) ⊓ V.val ⟨0, 0, fun β => ω (G.partition_block.fst_2 β), γ⟩ ≤ x'.eval V.val →
  prime_excluded_weighted_sum_group_action_invariance A a.q (x.eval V.val) (x'.eval V.val) ≤ γ * K.sig * K.J * valued_lattice.rel (x.eval V.val) (x'.eval V.val) -
    a.relation_val z (x.eval V.val) - a.relation_val 0 (x'.eval V.val) + K.scaled_lambda 2 * K.J
def condition_modular_approximation : Prop := ∀ (𝒲 : List (boolean_formula (G.step_data_transference_main dep (ι → ℤ)))) (M : ℤ), (∀ x ∈ 𝒲, x.holds_free_lattice_evaluation a.valid_encoding_structure_conditional_midpoint_protocol) → (𝒲.map expression_node_count).sum ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ P ∈ K.S.W, P ≠ a.q ∧ ¬ ((P : ℕ) : ℤ) ∣ M ∧
    ∃ E : solution_structure_valuation_derivation_core dep → product_finite_type → ZMod ((P : ℕ) ^ n), uniform_random_variable (fun ω α => E α ω) ∧ ∀ x ∈ 𝒲, |valued_lattice.val (x.eval V.val) -
      valued_lattice.val (x.eval fun i => a.weighted_subvariety_family i.y i.s i.t (i.β * K.sig) P E)| ≤ expression_node_count x * (6 / (K.Q : ℝ) ^ 4)
end

def lattice_width_height_bounds : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ V : a.auxiliary_construction_data, condition_linear_form_upper_bound V
def condition_lower_bound_holds : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ V : a.auxiliary_construction_data, condition_linear_form_lower_bound V
def effective_torsion_bounds : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.Std → valid_index_config K dep τ → ∀ V : a.auxiliary_construction_data, condition_divisibility_step_bound V
def Liouville : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ V : a.auxiliary_construction_data, condition_liouville_inequality V
def reduction_map_structure : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
  (a : main_data_bundle K dep τ), K.parameter_constraints_scaled_element_existence → valid_index_config K dep τ → ∀ V : a.auxiliary_construction_data, condition_modular_approximation V

def scaled_weighted_eval {ι V : Type} (q : ℕ) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (y : V → ι → ℤ) (e : V → ι → ℕ) (v : V) : ι → ℤ :=
  fun l => y v l * (q : ℤ) ^ (algebraic_structure_data_centralizer_adjoin_approximation l - e v l)
def kernel_bound_property : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} (T : problem_data) (K : descent_data_structure_valuation_derivation_core_2 d T.n) (s : module_map_teichmuller.scale_params) (m : ℕ),
  local_field_graph_evaluation.derivation_valuation_structure_valuation_quadratic_form_bounds T s m → K.Q = 100 * m ^ 3 → valid_index_config K T.dep T.τ ∧ T.rules.length ≤ K.Q ∧
    ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q
def valuation_exp_bounds_2 : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} (T : problem_data) {K : descent_data_structure_valuation_derivation_core_2 d T.n} (a : main_data_bundle K T.dep T.τ) (Q' : ℕ)
  (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.parameter_constraints_scaled_element_existence → K.Q ^ 12 ≤ Q' → admissible_data_approximation_framework_2 T Q' K.J a.q y e →
  (∀ v l, e v l ≤ a.algebraic_structure_data_centralizer_adjoin_approximation l) ∧ (∀ v, a.good_sequence_properties (scaled_weighted_eval a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v)) ∧ scaled_weighted_eval a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e T.o = 0 ∧
    ∀ v ∈ T.small, coefficient_factorization_main_implication_chain_2 K a.q a.algebraic_structure_data_centralizer_adjoin_approximation (scaled_weighted_eval a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v)
def division_bounds_and_coefficient_mapping : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} (T : problem_data) {K : descent_data_structure_valuation_derivation_core_2 d T.n} (a : main_data_bundle K T.dep T.τ) (V : a.auxiliary_construction_data)
  (s : module_map_teichmuller.scale_params) (m Q' : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ), K.parameter_constraints_scaled_element_existence → local_field_graph_evaluation.derivation_valuation_structure_valuation_quadratic_form_bounds T s m → K.Q = 100 * m ^ 3 →
  K.Q ^ 12 ≤ Q' → admissible_data_approximation_framework_2 T Q' K.J a.q y e → (∀ r ∈ T.rules, a.good_weight_condition r.ω) → condition_linear_form_upper_bound V → condition_linear_form_lower_bound V → condition_divisibility_step_bound V → condition_liouville_inequality V →
  ∃ L : local_field_graph_evaluation.local_field_structure T s m (fun v l => negation_vector (y v l) / K.J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
    ∀ x : boolean_formula (local_field_graph_evaluation.extended_graph_type T), valued_lattice.val (x.eval L.val) =
      valued_lattice.val ((x.map (G.step_data_transference_main.map fun v : local_field_graph_evaluation.main_hypothesis_structure_valuation_geometric_conditions_2 T => scaled_weighted_eval a.q a.algebraic_structure_data_centralizer_adjoin_approximation y e v.1)).eval V.val)
def main_standard_kernel_claim : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} (T : problem_data) (K : descent_data_structure_valuation_derivation_core_2 d T.n) (s : module_map_teichmuller.scale_params) (m Q' : ℕ), K.Std →
  local_field_graph_evaluation.derivation_valuation_structure_valuation_quadratic_form_bounds T s m → K.Q = 100 * m ^ 3 → K.Q ^ 12 ≤ Q' → local_field_graph_evaluation.main_sieve_existence_local_field_graph_evaluation T s m Q' K.J

end bounded_height_framework.E.scale_params
