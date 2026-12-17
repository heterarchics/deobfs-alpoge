import Proofs.tower_exp_approximation

noncomputable section
namespace bounded_height_framework.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula sieve_parameter_context)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable (T : bounded_height_framework.problem_data)

def triplet_structure : Type := T.V × Bool
instance : Zero (triplet_structure T) := ⟨(T.o, false)⟩
abbrev shift_le_x : Type := G.step_data_transference_main T.dep (triplet_structure T)
def shift_le_x.base_change_data (m : ℕ) (a : shift_le_x T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def shift_le_x.is_good_element_predicate (a : shift_le_x T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def shift_le_x.option_flagged_extended_graph : Option T.V → shift_le_x T → Prop
  | some z, a => a.y = (z, true) ∨ shift_le_x.is_good_element_predicate T a
  | none, a => a.y.2 = false
def up (s : sieve_parameter_context) (b : Bool) (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)) : boolean_formula (shift_le_x T) :=
  x.bind_2 fun a => G.sieve_parameter_context.S T.dep s (G.map_2 (fun v => ((v, b) : triplet_structure T)) a)

structure local_field_structure (s : sieve_parameter_context) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : valued_complete_lattice 𝔏]
  val : shift_le_x T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  fintype_index : bounded_height_framework.rule_2 T.ι T.V → bounded_height_framework.rule_entry T.ι T.V → 𝔏 → 𝔏 → ℝ
  io_nonneg : ∀ x x' : boolean_formula (shift_le_x T), 0 ≤ io (x.eval val) (x'.eval val)
  upper_bound_depth_rel : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', fintype_index r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * valued_lattice.rel S S'
  triangle_inequality_sieve_tower_construction_3 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', fintype_index r f S S'' ≤ fintype_index r f S S' + fintype_index r f S' S''
  sup_subadditive_sieve_tower_construction : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : boolean_formula (shift_le_x T)) S, fintype_index r f (x.eval val ⊔ x'.eval val) S ≤
    fintype_index r f (x.eval val) S + fintype_index r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  inf_subadditive_sieve_tower_construction : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : boolean_formula (shift_le_x T)) S, fintype_index r f S (x.eval val ⊓ x'.eval val) ≤
    fintype_index r f S (x.eval val) + fintype_index r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : boolean_formula (shift_le_x T)), x.holds_free_lattice_evaluation (shift_le_x.base_change_data T m) → expression_node_count x ≤ w → Ψ v (x.eval val) ≤ ε
  classified_sets_in : ∀ v (x x' : boolean_formula (shift_le_x T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  exists_intermediate_set : ∀ v a, shift_le_x.base_change_data T m a → shift_le_x.option_flagged_extended_graph T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, fintype_index r f (val (G.sieve_parameter_context.Z_satisfies_relation T.dep s ((r.z, true) : triplet_structure T) {f.ϖ} r.θ))
    (val (G.sieve_parameter_context.Z_satisfies_relation T.dep s (0 : triplet_structure T) {f.ϖ} (f.g + r.θ))) ≤ ε
  conjugate_bound_inequality : ∀ r ∈ T.rules, ∀ x x' : boolean_formula (shift_le_x T), x.holds_free_lattice_evaluation (shift_le_x.base_change_data T m) → x'.holds_free_lattice_evaluation (shift_le_x.base_change_data T m) → x.holds_free_lattice_evaluation (shift_le_x.option_flagged_extended_graph T (some r.z)) →
    x'.holds_free_lattice_evaluation (shift_le_x.option_flagged_extended_graph T none) → expression_node_count x + expression_node_count x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.sieve_parameter_context.predicate_monotone_in_radius_v2 T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * valued_lattice.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => fintype_index r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] local_field_structure.rk

def local_field_structure.simultaneous_approximation_property_sieve_bilinear_intersection_axioms {s : sieve_parameter_context} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : local_field_structure T s m dp w ε)
    (𝒲 : List (boolean_formula (shift_le_x T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ) (E : G.seminorm_structure T.dep → probabilistic_independence_bounds.saturation_set → ZMod (p ^ T.n))
    (fin_suffix : T.V → T.ι → ZMod (p ^ T.n)) : Prop :=
  ∀ x ∈ 𝒲, |valued_lattice.val (x.eval L.val) -
    valued_lattice.val ((x.map (G.step_data_transference_main.map fun v : triplet_structure T => fin_suffix v.1)).eval (G.step_construction ζ E σ))| ≤ expression_node_count x * ε

def feasible_set_def (s : sieve_parameter_context) : List (boolean_formula (shift_le_x T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

def main_sieve_existence_local_field_graph_evaluation (s : sieve_parameter_context) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → bounded_height_framework.one_le_pow_2 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, bounded_height_framework.E.admissible_data_approximation_framework_2 T Q J q y e →
    ∃ L : local_field_structure T s m (fun v l => bounded_height_framework.one_le_pow_2 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ)
          (E : G.seminorm_structure T.dep → probabilistic_independence_bounds.saturation_set → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ module_map_teichmuller.global_zeta_properties ζ (σ ^ 2) ∧
          probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, bounded_height_framework.E.congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.simultaneous_approximation_property_sieve_bilinear_intersection_axioms T (feasible_set_def T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {T}
structure lie_submodule_congruence_data (T : bounded_height_framework.problem_data) (s : sieve_parameter_context) (m : ℕ) : Prop where
  wf : T.problem_valid
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  nilpotent_part_in_domain : 1 ≤ m * s.N

variable (T)
def local_field_structure.ev {s : sieve_parameter_context} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : local_field_structure T s m dp w ε) (b : Bool)
    (x : boolean_formula (bounded_height_framework.move_type T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end bounded_height_framework.E.local_field_graph_evaluation
