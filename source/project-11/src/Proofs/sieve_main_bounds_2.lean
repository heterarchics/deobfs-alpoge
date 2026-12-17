import Proofs.admissible_prime_approximation

noncomputable section

namespace multivariate_polynomial_homogeneous.sieve_main_bounds
open entropy_decomposition_determinant bounded_height_framework
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable (T : bounded_height_framework.problem_data)

def tagged_vertex : Type := T.V × Bool

instance : Zero (tagged_vertex T) := ⟨(T.o, false)⟩

abbrev indexed_family_sieve_main_bounds : Type := G.step_data_module_map_teichmuller T.dep (tagged_vertex T)

def indexed_family_sieve_main_bounds.valid_params_structure (m : ℕ) (a : indexed_family_sieve_main_bounds T) : Prop :=
  (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
    |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)

def indexed_family_sieve_main_bounds.is_trivial_element (a : indexed_family_sieve_main_bounds T) : Prop := a.y = 0 ∧ a.s ≤ a.t

def indexed_family_sieve_main_bounds.is_compatible_with_vertex : Option T.V → indexed_family_sieve_main_bounds T → Prop
  | some z, a => a.y = (z, true) ∨ indexed_family_sieve_main_bounds.is_trivial_element T a
  | none, a => a.y.2 = false

def lift_family_sieve_main_bounds (s : scale_params) (b : Bool) (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)) : boolean_formula (indexed_family_sieve_main_bounds T) :=
  x.bind_2 fun a => G.scale_params.S T.dep s (G.map_3 (fun v => ((v, b) : tagged_vertex T)) a)

structure sieve_data_sieve_main_bounds (s : scale_params) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  carrier : Type
  [h_rank : valued_complete_lattice carrier]
  value : indexed_family_sieve_main_bounds T → carrier
  slope : Option T.V → carrier → ℝ
  carrier_to_real_2 : carrier → carrier → ℝ
  carrier_to_real : bounded_height_framework.rule_2 T.ι T.V → bounded_height_framework.rule_entry T.ι T.V → carrier → carrier → ℝ
  h_sieve_nonneg : ∀ x x' : boolean_formula (indexed_family_sieve_main_bounds T), 0 ≤ carrier_to_real_2 (x.eval value) (x'.eval value)
  sieve_condition : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S',
    carrier_to_real r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * valued_lattice.rel S S'
  sieve_rule_bound : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'',
    carrier_to_real r f S S'' ≤ carrier_to_real r f S S' + carrier_to_real r f S' S''
  rule_formula_bound : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : boolean_formula (indexed_family_sieve_main_bounds T)) S,
    carrier_to_real r f (x.eval value ⊔ x'.eval value) S ≤
      carrier_to_real r f (x.eval value) S + carrier_to_real r f (x'.eval value) S +
        carrier_to_real_2 (x.eval value) (x'.eval value)
  rule_satisfaction : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : boolean_formula (indexed_family_sieve_main_bounds T)) S,
    carrier_to_real r f S (x.eval value ⊓ x'.eval value) ≤
      carrier_to_real r f S (x.eval value) + carrier_to_real r f S (x'.eval value) +
        carrier_to_real_2 (x.eval value) (x'.eval value)
  max_difference_of_two_omegas_bound : ∀ v (x : boolean_formula (indexed_family_sieve_main_bounds T)), x.holds_free_lattice_evaluation (indexed_family_sieve_main_bounds.valid_params_structure T m) → expression_node_count x ≤ w →
    slope v (x.eval value) ≤ ε
  h_sieve_bound_2 : ∀ v (x x' : boolean_formula (indexed_family_sieve_main_bounds T)),
    slope v (x.eval value) + slope v (x'.eval value) + carrier_to_real_2 (x.eval value) (x'.eval value) ≤
      slope v (x.eval value ⊔ x'.eval value) + slope v (x.eval value ⊓ x'.eval value) + ε
  slope_lower_bound_2 : ∀ v a, indexed_family_sieve_main_bounds.valid_params_structure T m a → indexed_family_sieve_main_bounds.is_compatible_with_vertex T v a → -ε ≤ slope v (value a)
  rules_forall : ∀ r ∈ T.rules, ∀ f ∈ r.pl,
    carrier_to_real r f (value (G.scale_params.of_target T.dep s ((r.z, true) : tagged_vertex T) {f.ϖ}
        r.θ))
      (value (G.scale_params.of_target T.dep s (0 : tagged_vertex T) {f.ϖ} (f.g + r.θ))) ≤ ε
  liouville : ∀ r ∈ T.rules, ∀ x x' : boolean_formula (indexed_family_sieve_main_bounds T), x.holds_free_lattice_evaluation (indexed_family_sieve_main_bounds.valid_params_structure T m) →
    x'.holds_free_lattice_evaluation (indexed_family_sieve_main_bounds.valid_params_structure T m) → x.holds_free_lattice_evaluation (indexed_family_sieve_main_bounds.is_compatible_with_vertex T (some r.z)) →
    x'.holds_free_lattice_evaluation (indexed_family_sieve_main_bounds.is_compatible_with_vertex T none) → expression_node_count x + expression_node_count x' ≤ w →
    (∀ β, x.eval value ≤ value ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval value ⊔ x'.eval value) ⊓ value (G.scale_params.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s r.ω r.γ) ≤ x'.eval value
        →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
        valued_lattice.rel (x.eval value) (x'.eval value) ≤
      (r.pl.map fun f => carrier_to_real r f (x.eval value) (x'.eval value)).sum -
        slope (some r.z) (x.eval value) - slope none (x'.eval value) + ε

attribute [instance] sieve_data_sieve_main_bounds.h_rank

def sieve_data_sieve_main_bounds.sieve_approximation_property_sieve_main_bounds {s : scale_params} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : sieve_data_sieve_main_bounds T s m dp w ε) (𝒲 : List (boolean_formula (indexed_family_sieve_main_bounds T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ)
    (E : G.is_norm_on_R2 T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)) (fin_suffix : T.V → T.ι → ZMod (p ^
        T.n)) : Prop :=
  ∀ x ∈ 𝒲, |valued_lattice.val (x.eval L.value) -
    valued_lattice.val ((x.map (G.step_data_module_map_teichmuller.map fun v : tagged_vertex T => fin_suffix v.1)).eval (G.eval_step_bound ζ E σ))| ≤ expression_node_count x * ε

def sieve_test_list (s : scale_params) : List (boolean_formula (indexed_family_sieve_main_bounds T)) := T.rules.flatMap fun r =>
  lift_family_sieve_main_bounds T s true r.S :: (lift_family_sieve_main_bounds T s true r.S ⊓ lift_family_sieve_main_bounds T s false (r.K
      T.o)) ::
    r.pl.flatMap fun f =>
      [lift_family_sieve_main_bounds T s true r.S ⊓ lift_family_sieve_main_bounds T s false f.P,
        lift_family_sieve_main_bounds T s true r.S ⊓ lift_family_sieve_main_bounds T s true (.atom (.t r.z {f.ϖ}
            r.θ))]

def sieve_existence_statement (s : scale_params) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → negation_vector M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, bounded_height_framework.E.admissible_data_approximation_framework_3 T Q J q y e →
    ∃ L : sieve_data_sieve_main_bounds T s m (fun v l => negation_vector (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p)
        (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ) (E : G.is_norm_on_R2 T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^
            T.n)),
        ¬ (p : ℤ) ∣ q * M ∧ module_map_teichmuller.global_zeta_properties ζ (σ ^ 2) ∧ probabilistic_independence_bounds.uniform_random_variable (fun ω α => E α ω) ∧
          (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, bounded_height_framework.E.congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y'
              v)) →
            L.sieve_approximation_property_sieve_main_bounds T (sieve_test_list T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

structure sieve_hypotheses_sieve_main_bounds (T : bounded_height_framework.problem_data) (s : scale_params) (m : ℕ) : Prop where
  problem_valid_2 : T.problem_valid
  tau_le_one_2 : ∀ l, T.τ l ≤ 1
  tail_span_le_full_span : T.k ≤ m
  ack_bound_by_iterate_bounded_complex_field_properties : s.A ≤ m
  epsilon_upper_bound_one_over_hundred : s.ε ≤ 1
  lattice_norm_exp_bound : s.N ≤ 1
  h_lower_bound_6 : 1 ≤ m * s.N

def sieve_data_sieve_main_bounds.eval_carrier_element {s : scale_params} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
    (L : sieve_data_sieve_main_bounds T s m dp w ε) (b : Bool) (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)) : L.carrier :=
  (lift_family_sieve_main_bounds T s b x).eval L.value

def function_property_f (F : ℕ → ℕ) : Prop := ∀ (T : bounded_height_framework.problem_data) (s : scale_params) (m : ℕ), T.problem_valid →
  (∀ l, T.τ l ≤ 1) → T.k ≤ m → s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N →
  ∀ J : ℝ, F m ≤ J → sieve_existence_statement T s m (F m) J

def rules_boundedness : Prop := ∀ (T : bounded_height_framework.problem_data), T.problem_valid → ∀ k' : ℕ, T.k ≤ k' →
  ∀ r ∈ T.rules,
  r.S.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k') ∧ (r.K T.o).holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k') ∧ expression_node_count (r.K
      T.o) ≤ T.k ∧
  0 ≤ r.γ ∧ r.γ ≤ T.k ∧ r.pl.length ≤ T.k ∧
  ∀ f ∈ r.pl, 0 ≤ f.g ∧ f.g ≤ T.k ∧ f.P.holds_free_lattice_evaluation (move_type.valid_encoding_structure_conditional_midpoint_protocol k') ∧ expression_node_count f.P ≤
      T.k ∧
    (boolean_formula.atom (move_type.t r.z {f.ϖ} r.θ) : boolean_formula (bounded_height_framework.move_type T.ι T.V)).holds_free_lattice_evaluation
        (move_type.valid_encoding_structure_conditional_midpoint_protocol k')

def eval_size_bound_sieve_main_bounds : Prop := ∀ (T : bounded_height_framework.problem_data) (s : scale_params) (m : ℕ), sieve_hypotheses_sieve_main_bounds T s m →
  ∀ (b : Bool) (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)), expression_node_count (lift_family_sieve_main_bounds T s b x) ≤ 7 * m ^ 2 * expression_node_count x

def rule_K_decomposition : Prop := ∀ (T : bounded_height_framework.problem_data), T.problem_valid → ∀ r ∈ T.rules,
  expression_node_count (r.K T.o) = 1 + (r.pl.map fun f => expression_node_count f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.holds_free_lattice_evaluation (fun a => a.valid_encoding_structure_conditional_midpoint_protocol T.k ∧ a.stabilized_up_to_n T.small) ∧
    (move_type.t T.o {f.ϖ} (f.g + r.θ) : bounded_height_framework.move_type T.ι
        T.V).valid_encoding_structure_conditional_midpoint_protocol T.k

def false_branch_membership : Prop := ∀ (T : bounded_height_framework.problem_data) (s : scale_params) (m : ℕ), sieve_hypotheses_sieve_main_bounds T s m →
  ∀ x : boolean_formula (bounded_height_framework.move_type T.ι T.V), x.holds_free_lattice_evaluation
      (fun a => a.valid_encoding_structure_conditional_midpoint_protocol T.k ∧ a.stabilized_up_to_n T.small) →
    (lift_family_sieve_main_bounds T s false x).holds_free_lattice_evaluation (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T none a)

def true_branch_atom_membership_sieve_main_bounds_3 : Prop := ∀ (T : bounded_height_framework.problem_data) (s : scale_params) (m : ℕ), sieve_hypotheses_sieve_main_bounds T s m →
  ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ), (move_type.t z U θ : bounded_height_framework.move_type T.ι
      T.V).valid_encoding_structure_conditional_midpoint_protocol T.k →
    (lift_family_sieve_main_bounds T s true (.atom (.t z U θ))).holds_free_lattice_evaluation
      (fun a => indexed_family_sieve_main_bounds.valid_params_structure T m a ∧ indexed_family_sieve_main_bounds.is_compatible_with_vertex T (some z) a)

def set_membership_and_size_bounds : Prop := ∀ (T : bounded_height_framework.problem_data) (s : scale_params) (m : ℕ), sieve_hypotheses_sieve_main_bounds T s m →
  (∀ x ∈ sieve_test_list T s, x.holds_free_lattice_evaluation (indexed_family_sieve_main_bounds.valid_params_structure T m) ∧ expression_node_count x ≤ 35 * m ^ 3) ∧
  ((sieve_test_list T s).map expression_node_count).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, lift_family_sieve_main_bounds T s true r.S ∈ sieve_test_list T s ∧
    (lift_family_sieve_main_bounds T s true r.S ⊓ lift_family_sieve_main_bounds T s false (r.K T.o)) ∈ sieve_test_list T s ∧
    ∀ f ∈ r.pl, (lift_family_sieve_main_bounds T s true r.S ⊓ lift_family_sieve_main_bounds T s false f.P) ∈ sieve_test_list T s ∧
      (lift_family_sieve_main_bounds T s true r.S ⊓ lift_family_sieve_main_bounds T s true (.atom (.t r.z {f.ϖ}
          r.θ))) ∈ sieve_test_list T s

def main_implication_chain_sieve_main_bounds : Prop := eval_size_bound_sieve_main_bounds → false_branch_membership → true_branch_atom_membership_sieve_main_bounds_3 →
  rule_K_decomposition → rules_boundedness → set_membership_and_size_bounds

end multivariate_polynomial_homogeneous.sieve_main_bounds
