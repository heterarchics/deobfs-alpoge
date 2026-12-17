import Proofs.admissible_prime_approximation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula scale_params)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable (T : bounded_height_framework.problem_data)

def witt_vector_family : Type := T.V × Bool
instance : Zero (witt_vector_family T) := ⟨(T.o, false)⟩
abbrev good_point_structure_auxiliary_data_good_points : Type := G.step_data_module_map_teichmuller T.dep (witt_vector_family T)
def good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol (m : ℕ) (a : good_point_structure_auxiliary_data_good_points T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def good_point_structure_auxiliary_data_good_points.is_trivial_element (a : good_point_structure_auxiliary_data_good_points T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def good_point_structure_auxiliary_data_good_points.option_flagged_extended_graph : Option T.V → good_point_structure_auxiliary_data_good_points T → Prop
  | some z, a => a.y = (z, true) ∨ good_point_structure_auxiliary_data_good_points.is_trivial_element T a
  | none, a => a.y.2 = false
def up (s : scale_params) (b : Bool) (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)) : boolean_formula (good_point_structure_auxiliary_data_good_points T) :=
  x.bind_2 fun a => G.scale_params.S T.dep s (G.map_3 (fun v => ((v, b) : witt_vector_family T)) a)

structure local_field_structure (s : scale_params) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : valued_complete_lattice 𝔏]
  val : good_point_structure_auxiliary_data_good_points T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  fintype_index : bounded_height_framework.rule_2 T.ι T.V → bounded_height_framework.rule_entry T.ι T.V → 𝔏 → 𝔏 → ℝ
  io_nonneg : ∀ x x' : boolean_formula (good_point_structure_auxiliary_data_good_points T), 0 ≤ io (x.eval val) (x'.eval val)
  upper_bound_sieve_tower_construction : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', fintype_index r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * valued_lattice.rel S S'
  triangle_inequality_sieve_tower_construction_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', fintype_index r f S S'' ≤ fintype_index r f S S' + fintype_index r f S' S''
  sup_subadditivity_sieve_tower_construction : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : boolean_formula (good_point_structure_auxiliary_data_good_points T)) S, fintype_index r f (x.eval val ⊔ x'.eval val) S ≤
    fintype_index r f (x.eval val) S + fintype_index r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  inf_subadditivity : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : boolean_formula (good_point_structure_auxiliary_data_good_points T)) S, fintype_index r f S (x.eval val ⊓ x'.eval val) ≤
    fintype_index r f S (x.eval val) + fintype_index r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : boolean_formula (good_point_structure_auxiliary_data_good_points T)), x.holds_free_lattice_evaluation (good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m) → expression_node_count x ≤ w → Ψ v (x.eval val) ≤ ε
  classified_sets_in : ∀ v (x x' : boolean_formula (good_point_structure_auxiliary_data_good_points T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  kernel_trivial_on_subspace : ∀ v a, good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m a → good_point_structure_auxiliary_data_good_points.option_flagged_extended_graph T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, fintype_index r f (val (G.scale_params.of_target T.dep s ((r.z, true) : witt_vector_family T) {f.ϖ} r.θ))
    (val (G.scale_params.of_target T.dep s (0 : witt_vector_family T) {f.ϖ} (f.g + r.θ))) ≤ ε
  conjugate_bound_inequality : ∀ r ∈ T.rules, ∀ x x' : boolean_formula (good_point_structure_auxiliary_data_good_points T), x.holds_free_lattice_evaluation (good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m) → x'.holds_free_lattice_evaluation (good_point_structure_auxiliary_data_good_points.valid_encoding_structure_conditional_midpoint_protocol T m) → x.holds_free_lattice_evaluation (good_point_structure_auxiliary_data_good_points.option_flagged_extended_graph T (some r.z)) →
    x'.holds_free_lattice_evaluation (good_point_structure_auxiliary_data_good_points.option_flagged_extended_graph T none) → expression_node_count x + expression_node_count x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.scale_params.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * valued_lattice.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => fintype_index r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] local_field_structure.rk

def local_field_structure.approximation_condition_local_field_graph_evaluation {s : scale_params} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : local_field_structure T s m dp w ε)
    (𝒲 : List (boolean_formula (good_point_structure_auxiliary_data_good_points T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ) (E : G.is_norm_on_R2 T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n))
    (fin_suffix : T.V → T.ι → ZMod (p ^ T.n)) : Prop :=
  ∀ x ∈ 𝒲, |valued_lattice.val (x.eval L.val) -
    valued_lattice.val ((x.map (G.step_data_module_map_teichmuller.map fun v : witt_vector_family T => fin_suffix v.1)).eval (G.eval_step_bound ζ E σ))| ≤ expression_node_count x * ε

variable {T}
structure wellformedness_conditions (T : bounded_height_framework.problem_data) (s : scale_params) (m : ℕ) : Prop where
  wf : T.problem_valid
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  nilpotent_part_in_domain : 1 ≤ m * s.N

variable (T)
def local_field_structure.ev {s : scale_params} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : local_field_structure T s m dp w ε) (b : Bool)
    (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end bounded_height_framework.E.local_field_graph_evaluation
