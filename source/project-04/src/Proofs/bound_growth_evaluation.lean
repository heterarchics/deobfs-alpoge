import Proofs.empty
import Proofs.bounded_rule_computability

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

def bound_growth_property (F : ℕ → ℕ) : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ), T.problem_valid → (∀ l, T.τ l ≤ 1) → T.k ≤ m →
  s.A ≤ m → s.ε ≤ 1 → s.N ≤ 1 → 1 ≤ m * s.N → ∀ J : ℝ, F m ≤ J → main_sieve_existence_local_field_graph_evaluation T s m (F m) J
def existence_of_bound_local_field_graph_evaluation : Prop := ∀ F : ℕ → ℕ, bound_growth_property F → bounded_height_framework.E.function_satisfies_prime_property F

def weight_growth_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ), valid_induction_hypothesis T s m → ∀ (b : Bool) (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)),
  expression_node_count (up T s b x) ≤ 7 * m ^ 2 * expression_node_count x
def rule_rank_bound : Prop := ∀ (T : bounded_height_framework.problem_data), T.problem_valid → ∀ r ∈ T.rules,
  expression_node_count (r.K T.o) = 1 + (r.pl.map fun f => expression_node_count f.P + 1).sum ∧
  ∀ f ∈ r.pl, f.P.holds_free_lattice_evaluation (fun a => a.valid_encoding_structure_conditional_midpoint_protocol T.k ∧ a.stabilized_up_to_n T.small) ∧
    (bounded_height_framework.move_type.t T.o {f.ϖ} (f.g + r.θ) : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k

def m_bound_membership : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ), valid_induction_hypothesis T s m →
  (G.ultrafilter_limit_structure_reduction_valuation_roth.M T.dep s : boolean_formula (cone_small_valuation T)).holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.trivial_flag_extended_graph T a) ∧
  (G.ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound T.dep s : boolean_formula (cone_small_valuation T)).holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.trivial_flag_extended_graph T a)
def up_preserves_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ), valid_induction_hypothesis T s m → ∀ x : boolean_formula (bounded_height_framework.move_type T.ι T.V),
  x.holds_free_lattice_evaluation (fun a => a.valid_encoding_structure_conditional_midpoint_protocol T.k ∧ a.stabilized_up_to_n T.small) → (up T s false x).holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T none a)
def up_atom_preserves_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ), valid_induction_hypothesis T s m → ∀ (z : T.V) (U : Finset T.ι) (θ : ℝ),
  (bounded_height_framework.move_type.t z U θ : bounded_height_framework.move_type T.ι T.V).valid_encoding_structure_conditional_midpoint_protocol T.k →
  (up T s true (.atom (.t z U θ))).holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T (some z) a)
def up_eval_leq_M_eval_local_field_graph_evaluation : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) {𝔏 : Type} [Lattice 𝔏] (val : cone_small_valuation T → 𝔏) (b : Bool)
  (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)), (up T s b x).eval val ≤ (G.ultrafilter_limit_structure_reduction_valuation_roth.M T.dep s : boolean_formula (cone_small_valuation T)).eval val
def M_eval_leq_single_local_field_graph_evaluation : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) {𝔏 : Type} [Lattice 𝔏] (val : cone_small_valuation T → 𝔏) (β : G.partition_block T.dep),
  (G.ultrafilter_limit_structure_reduction_valuation_roth.M T.dep s : boolean_formula (cone_small_valuation T)).eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩

def rule_conclusion_eval_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) {𝔏 : Type} [Lattice 𝔏] (val : cone_small_valuation T → 𝔏) (r : bounded_height_framework.rule_2 T.ι T.V),
  (up T s false (.atom (.c r.ω r.γ))).eval val ≤ (up T s false (r.K T.o)).eval val ∧
  ∀ f ∈ r.pl, (up T s false f.P).eval val ⊓ (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))).eval val ≤
    (up T s false (r.K T.o)).eval val

def psi_lower_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : local_field_structure T s m dp w ε) (v : Option T.V) (x : boolean_formula (cone_small_valuation T)), x.holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T v a) → expression_node_count x ≤ w →
  -((3 * (expression_node_count x : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val)
def io_upper_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : local_field_structure T s m dp w ε), 0 ≤ ε → ∀ (v : Option T.V) (x x' : boolean_formula (cone_small_valuation T)),
  x.holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T v a) → x'.holds_free_lattice_evaluation (fun a => cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m a ∧ cone_small_valuation.option_flagged_extended_graph T v a) → expression_node_count x + expression_node_count x' ≤ w →
  L.io (x.eval L.val) (x'.eval L.val) ≤ 3 * w * ε
def psi_implies_io : Prop := psi_lower_bound → io_upper_bound

def atom_eval_error_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : local_field_structure T s m dp w ε), valid_induction_hypothesis T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.scaled_chain_ratio_function r f (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) (L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ 7 * w * ε
def main_bound_chain_1 : Prop := io_upper_bound → m_bound_membership → up_atom_preserves_bound → up_preserves_bound → weight_growth_bound → rule_rank_bound → rule_evaluation_bound_local_field_graph_evaluation → atom_eval_error_bound
def rule_eval_error_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : local_field_structure T s m dp w ε), valid_induction_hypothesis T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules, ∀ f ∈ r.pl,
  L.scaled_chain_ratio_function r f (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    dp r.z f.ϖ * (f.g * s.N) * (valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P) +
      valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) + 10 * w * ε
def main_bound_chain_2 : Prop := io_upper_bound → atom_eval_error_bound → up_preserves_bound → up_atom_preserves_bound → weight_growth_bound → rule_rank_bound → rule_evaluation_bound_local_field_graph_evaluation → rule_conclusion_eval_bound → rule_eval_error_bound
def aggregated_rule_error_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : local_field_structure T s m dp w ε), valid_induction_hypothesis T s m → 0 ≤ ε → 14 * m ^ 3 ≤ w → ∀ r ∈ T.rules,
  ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g * (valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P) +
      valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum + 14 * (m : ℝ) * (w : ℝ) * ε / s.N
def main_bound_chain_3 : Prop := rule_eval_error_bound → psi_lower_bound → up_preserves_bound → up_atom_preserves_bound → weight_growth_bound → up_eval_leq_M_eval_local_field_graph_evaluation → M_eval_leq_single_local_field_graph_evaluation → rule_rank_bound → rule_evaluation_bound_local_field_graph_evaluation → rule_conclusion_eval_bound → aggregated_rule_error_bound

def eval_agrees_mod_pn_local_field_graph_evaluation_2 : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p)
  (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ) (E : G.dimension_parameters T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) → ∀ (b : Bool) (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)),
  G.eval_mod_p s ζ E σ y' x =
    ((up T s b x).map (G.step_data_transference_main.map fun v : valuation_ring_structure T => fun l => ((y' v.1 l : ℤ) : ZMod (p ^ T.n)))).eval (G.step_construction ζ E σ)
def lift_preserves_vanishing : Prop := ∀ (T : bounded_height_framework.problem_data) (Q : ℕ) (J : ℝ) (q : ℕ) (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ)
  (p : ℕ) (y' : T.V → T.ι → ℤ), T.problem_valid → bounded_height_framework.E.admissible_data_approximation_framework_2 T Q J q y e →
  (∀ v, bounded_height_framework.E.congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) → ∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0
def up_set_bounded_and_closed : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ), valid_induction_hypothesis T s m →
  (∀ x ∈ feasible_set_def T s, x.holds_free_lattice_evaluation (cone_small_valuation.valid_encoding_structure_conditional_midpoint_protocol T m) ∧ expression_node_count x ≤ 35 * m ^ 3) ∧ ((feasible_set_def T s).map expression_node_count).sum ≤ 35 * m ^ 3 ∧
  ∀ r ∈ T.rules, up T s true r.S ∈ feasible_set_def T s ∧ (up T s true r.S ⊓ up T s false (r.K T.o)) ∈ feasible_set_def T s ∧
    ∀ f ∈ r.pl, (up T s true r.S ⊓ up T s false f.P) ∈ feasible_set_def T s ∧
      (up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))) ∈ feasible_set_def T s
def main_hypothesis_bundle_local_field_graph_evaluation : Prop := weight_growth_bound → up_preserves_bound → up_atom_preserves_bound → rule_rank_bound → rule_evaluation_bound_local_field_graph_evaluation → up_set_bounded_and_closed

def lattice_val_rel_continuity_local_field_graph_evaluation_2 : Prop := ∀ {L₁ L₂ : Type} [Lattice L₁] [valued_lattice L₁] [Lattice L₂] [valued_lattice L₂] (a b : L₁) (a' b' : L₂)
  (α β : ℝ), |valued_lattice.val a - valued_lattice.val a'| ≤ α → |valued_lattice.val (a ⊓ b) - valued_lattice.val (a' ⊓ b')| ≤ β →
  |valued_lattice.rel a b - valued_lattice.rel a' b'| ≤ α + β
def rel_approximation_bound : Prop := ∀ (T : bounded_height_framework.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ)
  (L : local_field_structure T s m dp w ε), valid_induction_hypothesis T s m → 0 ≤ ε → 35 * m ^ 3 ≤ w →
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ)
    (E : G.dimension_parameters T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)) (y' : T.V → T.ι → ℤ),
  (∀ l, ((y' T.o l : ℤ) : ZMod (p ^ T.n)) = 0) →
  L.condition_modular_approximation T (feasible_set_def T s) ζ σ E (fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))) → ∀ r ∈ T.rules,
  |valued_lattice.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
      valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (r.K T.o))| ≤ 2 * (w * ε) ∧
  ∀ f ∈ r.pl, |valued_lattice.rel (L.ev T true r.S) (L.ev T false f.P) -
      valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' f.P)| ≤ 2 * (w * ε) ∧
    |valued_lattice.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
      valued_lattice.rel (G.eval_mod_p s ζ E σ y' r.S) (G.eval_mod_p s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε)
def main_theorem_hypotheses_local_field_graph_evaluation : Prop := eval_agrees_mod_pn_local_field_graph_evaluation_2 → up_set_bounded_and_closed → lattice_val_rel_continuity_local_field_graph_evaluation_2 → rel_approximation_bound
def weighted_sum_perturbation_bound_local_field_graph_evaluation_2 : Prop := ∀ {α : Type} (pl : List α) (c a b a' b' : α → ℝ) (γ R R' e δ : ℝ),
  0 ≤ δ → (∀ f ∈ pl, 0 ≤ c f) → |R - R'| ≤ δ → (∀ f ∈ pl, |a f - a' f| ≤ δ ∧ |b f - b' f| ≤ δ) →
  ((pl.map c).sum - γ) * R ≤ (pl.map fun f => c f * (a f + b f)).sum + e →
  ((pl.map c).sum - γ) * R' ≤ (pl.map fun f => c f * (a' f + b' f)).sum + (e + (|(pl.map c).sum - γ| + 2 * (pl.map c).sum) * δ)
def numeric_error_bound_inequality : Prop := ∀ (k m : ℕ) (C γ scaled_partial_sum_probabilistic_independence_bounds_2 : ℝ), 1 ≤ k → k ≤ m → 1 ≤ (m : ℝ) * scaled_partial_sum_probabilistic_independence_bounds_2 → 0 ≤ C → C ≤ k * k → 0 ≤ γ → γ ≤ k →
  14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / scaled_partial_sum_probabilistic_independence_bounds_2 +
    (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤ 1 / (m : ℝ)

end bounded_height_framework.E.local_field_graph_evaluation
