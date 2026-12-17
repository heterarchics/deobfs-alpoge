import Proofs.tower_exp_approximation

noncomputable section
namespace bounded_height_framework_2.E.local_field_graph_evaluation
open entropy_decomposition_determinant
open entropy_decomposition_determinant.module_map_teichmuller (galois_setting ultrafilter_limit_structure_reduction_valuation_roth)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (expression_node_count)

variable (T : bounded_height_framework_2.problem_data)

def valuation_ring_structure : Type := T.V × Bool
instance : Zero (valuation_ring_structure T) := ⟨(T.o, false)⟩
abbrev tale_point_data : Type := G.step_data_transference_main T.dep (valuation_ring_structure T)
def tale_point_data.density_condition_good_points_density (m : ℕ) (a : tale_point_data T) : Prop := (∀ β, a.s β ≤ 1 ∧ a.t β ≤ 1) ∧ (∃ β, 1 / 2 ≤ a.s β ∨ 1 / 2 ≤ a.t β) ∧
  |a.β| ≤ 2 * (m : ℝ) ^ 3 ∧ (a.y.2 = false → a.y.1 ∈ T.small)
def tale_point_data.trivial_flag_extended_graph (a : tale_point_data T) : Prop := a.y = 0 ∧ a.s ≤ a.t
def tale_point_data.option_flagged_extended_graph : Option T.V → tale_point_data T → Prop
  | some z, a => a.y = (z, true) ∨ tale_point_data.trivial_flag_extended_graph T a
  | none, a => a.y.2 = false
def up (s : ultrafilter_limit_structure_reduction_valuation_roth) (b : Bool) (x : galois_setting (bounded_height_framework_2.move_type T.ι T.V)) : galois_setting (tale_point_data T) :=
  x.G_bind fun a => G.ultrafilter_limit_structure_reduction_valuation_roth.S T.dep s (G.map_3 (fun v => ((v, b) : valuation_ring_structure T)) a)

structure local_field_structure (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ) (dp : T.V → T.ι → ℝ) (w : ℕ) (ε : ℝ) : Type 1 where
  𝔏 : Type
  [rk : valued_complete_lattice 𝔏]
  val : tale_point_data T → 𝔏
  Ψ : Option T.V → 𝔏 → ℝ
  io : 𝔏 → 𝔏 → ℝ
  index_reindexing_map : bounded_height_framework_2.rule_2 T.ι T.V → bounded_height_framework_2.rule_entry T.ι T.V → 𝔏 → 𝔏 → ℝ
  io_nonneg : ∀ x x' : galois_setting (tale_point_data T), 0 ≤ io (x.eval val) (x'.eval val)
  upper_bound_sieve_tower_construction : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S', index_reindexing_map r f S S' ≤ dp r.z f.ϖ * (f.g * s.N) * valued_lattice.rel S S'
  triangle_inequality_sieve_tower_construction_2 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ S S' S'', index_reindexing_map r f S S'' ≤ index_reindexing_map r f S S' + index_reindexing_map r f S' S''
  sup_subadditivity_sieve_tower_construction : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : galois_setting (tale_point_data T)) S, index_reindexing_map r f (x.eval val ⊔ x'.eval val) S ≤
    index_reindexing_map r f (x.eval val) S + index_reindexing_map r f (x'.eval val) S + io (x.eval val) (x'.eval val)
  inf_subadditivity : ∀ r ∈ T.rules, ∀ f ∈ r.pl, ∀ (x x' : galois_setting (tale_point_data T)) S, index_reindexing_map r f S (x.eval val ⊓ x'.eval val) ≤
    index_reindexing_map r f S (x.eval val) + index_reindexing_map r f S (x'.eval val) + io (x.eval val) (x'.eval val)
  top : ∀ v (x : galois_setting (tale_point_data T)), x.holds_free_lattice_evaluation (tale_point_data.density_condition_good_points_density T m) → expression_node_count x ≤ w → Ψ v (x.eval val) ≤ ε
  val_from_cols_superadditive_inequality : ∀ v (x x' : galois_setting (tale_point_data T)), Ψ v (x.eval val) + Ψ v (x'.eval val) + io (x.eval val) (x'.eval val) ≤
    Ψ v (x.eval val ⊔ x'.eval val) + Ψ v (x.eval val ⊓ x'.eval val) + ε
  kernel_trivial_on_subspace : ∀ v a, tale_point_data.density_condition_good_points_density T m a → tale_point_data.option_flagged_extended_graph T v a → -ε ≤ Ψ v (val a)
  con : ∀ r ∈ T.rules, ∀ f ∈ r.pl, index_reindexing_map r f (val (G.ultrafilter_limit_structure_reduction_valuation_roth.of_target T.dep s ((r.z, true) : valuation_ring_structure T) {f.ϖ} r.θ))
    (val (G.ultrafilter_limit_structure_reduction_valuation_roth.of_target T.dep s (0 : valuation_ring_structure T) {f.ϖ} (f.g + r.θ))) ≤ ε
  conjugate_bound_inequality : ∀ r ∈ T.rules, ∀ x x' : galois_setting (tale_point_data T), x.holds_free_lattice_evaluation (tale_point_data.density_condition_good_points_density T m) → x'.holds_free_lattice_evaluation (tale_point_data.density_condition_good_points_density T m) → x.holds_free_lattice_evaluation (tale_point_data.option_flagged_extended_graph T (some r.z)) →
    x'.holds_free_lattice_evaluation (tale_point_data.option_flagged_extended_graph T none) → expression_node_count x + expression_node_count x' ≤ w →
    (∀ β, x.eval val ≤ val ⟨0, 0, Pi.single β 1, 0⟩) →
    (x.eval val ⊔ x'.eval val) ⊓ val (G.ultrafilter_limit_structure_reduction_valuation_roth.step_indicator_diff_orthogonal_pair_lattice_steps T.dep s r.ω r.γ) ≤ x'.eval val →
    ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) * valued_lattice.rel (x.eval val) (x'.eval val) ≤
      (r.pl.map fun f => index_reindexing_map r f (x.eval val) (x'.eval val)).sum - Ψ (some r.z) (x.eval val) - Ψ none (x'.eval val) + ε
attribute [instance] local_field_structure.rk

def local_field_structure.simultaneous_approximation_property_sieve_bilinear_intersection_axioms {s : ultrafilter_limit_structure_reduction_valuation_roth} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : local_field_structure T s m dp w ε)
    (𝒲 : List (galois_setting (tale_point_data T))) {p : ℕ} [Fact p.Prime] [NeZero p]
    {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ) (E : G.dimension_parameters T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n))
    (fin_suffix : T.V → T.ι → ZMod (p ^ T.n)) : Prop :=
  ∀ x ∈ 𝒲, |valued_lattice.val (x.eval L.val) -
    valued_lattice.val ((x.map (G.step_data_transference_main.map fun v : valuation_ring_structure T => fin_suffix v.1)).eval (G.step_construction ζ E σ))| ≤ expression_node_count x * ε

def feasible_set_def (s : ultrafilter_limit_structure_reduction_valuation_roth) : List (galois_setting (tale_point_data T)) := T.rules.flatMap fun r =>
  up T s true r.S :: (up T s true r.S ⊓ up T s false (r.K T.o)) :: r.pl.flatMap fun f =>
    [up T s true r.S ⊓ up T s false f.P, up T s true r.S ⊓ up T s true (.atom (.t r.z {f.ϖ} r.θ))]

def main_sieve_existence_local_field_graph_evaluation (s : ultrafilter_limit_structure_reduction_valuation_roth) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : ℤ, M ≠ 0 → bounded_height_framework_2.iterate_F_R M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, bounded_height_framework_2.E.admissible_data_approximation_framework_2 T Q J q y e →
    ∃ L : local_field_structure T s m (fun v l => bounded_height_framework_2.iterate_F_R (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (ζ : measure_minkowski_constructions.greedy_basis_inductive W T.n) (σ : ℝ)
          (E : G.dimension_parameters T.dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ module_map_teichmuller.compatible_shift_sequences ζ (σ ^ 2) ∧
          probabilistic_independence_bounds.proper_analytic_action_data (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, bounded_height_framework_2.E.congruence_modulus_condition q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.simultaneous_approximation_property_sieve_bilinear_intersection_axioms T (feasible_set_def T s) ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {T}
structure valid_induction_hypothesis (T : bounded_height_framework_2.problem_data) (s : ultrafilter_limit_structure_reduction_valuation_roth) (m : ℕ) : Prop where
  wf : T.problem_valid
  tau : ∀ l, T.τ l ≤ 1
  k : T.k ≤ m
  A : s.A ≤ m
  e : s.ε ≤ 1
  N : s.N ≤ 1
  nilpotent_part_in_domain : 1 ≤ m * s.N

variable (T)
def local_field_structure.ev {s : ultrafilter_limit_structure_reduction_valuation_roth} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} (L : local_field_structure T s m dp w ε) (b : Bool)
    (x : galois_setting (bounded_height_framework_2.move_type T.ι T.V)) : L.𝔏 :=
  (up T s b x).eval L.val

end bounded_height_framework_2.E.local_field_graph_evaluation
