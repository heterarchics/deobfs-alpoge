import Proofs.flow_update_sieve_parameters
import Proofs.orthogonal_family_decomposition

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.homogeneous_eval_membership_relation bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block solution_structure_valuation_derivation_core)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure valid_index_config (K : descent_data_structure_valuation_derivation_core_2 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  dep_pos_and_le_n : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (partition_block dep) ≤ K.Q

def indicator_nonneg_real {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section section_name_3
variable (K : descent_data_structure_valuation_derivation_core_2 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev index_pair_type_sieve_bilinear_intersection_axioms : Type := partition_block dep × Fin (K.Q ^ 13 + 1)
abbrev connected_decomposition_group_action : Type := index_pair_type_sieve_bilinear_intersection_axioms K dep ⊕ solution_structure_valuation_derivation_core dep
def threshold_count (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def index_split_def (β : partition_block dep) : ℕ → connected_decomposition_group_action K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def S_bound : connected_decomposition_group_action K dep → ℝ
  | .inl x => K.bound_value + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.bound_value
  | .inr (_, true) => K.growth_rate_param
def coefficient_inl (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.fst_2 x.1.1) then indicator_nonneg_real (G.partition_block.snd_2 x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def index_two : connected_decomposition_group_action K dep × Fin n → ℝ≥0
  | (.inl x, j) => coefficient_inl K dep τ (x, j)
  | (.inr _, _) => 0
def coefficient_with_base : connected_decomposition_group_action K dep × Fin n → ℝ≥0
  | (.inl x, j) => coefficient_inl K dep τ (x, j)
  | (.inr (β, false), j) => indicator_nonneg_real (G.partition_block.snd_2 β) 0 j
  | (.inr (_, true), _) => 0
def le_base : solution_structure_valuation_derivation_core dep → connected_decomposition_group_action K dep
  | (β, false) => index_split_def K dep β (threshold_count K τ (G.partition_block.fst_2 β))
  | (β, true) => .inr (β, true)
def sc_nnreal (ω : ι → ℝ≥0) : solution_structure_valuation_derivation_core dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β) then indicator_nonneg_real (G.partition_block.snd_2 β) (threshold_count K τ (G.partition_block.fst_2 β)) j else 0
  | ((_, false), _) => 0
def coefficient_extended_true (ω : ι → ℝ≥0) : connected_decomposition_group_action K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => sc_nnreal K dep τ ω (x, j)
def recursive_polynomial_evaluation_main_implication_chain_2 (u : ℤ) (v : connected_decomposition_group_action K dep → ℤ) : connected_decomposition_group_action K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.fst_2 x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (index_split_def K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)
def weighted_sum_operator_z (z : ι → ℤ) : (connected_decomposition_group_action K dep → ℤ) → connected_decomposition_group_action K dep → ℤ :=
  flow_update (fun β : partition_block dep => le_base K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.partition_block.fst_2 β)
def weighted_sum_operator_y (y : ι → ℤ) : (connected_decomposition_group_action K dep → ℤ) → connected_decomposition_group_action K dep → ℤ :=
  flow_update (fun β : partition_block dep => (Sum.inr (β, false) : connected_decomposition_group_action K dep)) (fun β => .inr (β, true)) fun β => y (G.partition_block.fst_2 β)

structure main_data_structure_main_implication_chain_2 where
  I : Finset pair_index_type_entropy_decomposition_determinant
  I' : Finset pair_index_type_entropy_decomposition_determinant
  Z : connected_decomposition_group_action K dep → integer_valued_function
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  disjoint_spans_preserved : Disjoint I I'
  depends_on_inl : ∀ x, DependsOn (Z (.inl x)) (I : Set pair_index_type_entropy_decomposition_determinant)
  depends_on_z : ∀ x, DependsOn (Z (.inr x)) (I' : Set pair_index_type_entropy_decomposition_determinant)
  indexed_family_indep : realizes_L Z (S_bound K dep) 0
  transcendence_basis : realizes_L (Z ∘ le_base K dep τ) (S_bound K dep ∘ le_base K dep τ) 0
  lie_algebra_data : K.circuit_decomposition_def (Z ∘ Sum.inl) (coefficient_inl K dep τ) y₀ (K.scaled_lambda 60) 100 1
  lie_algebra_data_3 : K.circuit_decomposition_def Z (index_two K dep τ) y₀ (K.scaled_lambda 60) 100 1
  det_power_times_gamma : K.cubic_dominated yp ∧ K.circuit_decomposition_def Z (coefficient_with_base K dep τ) yp (K.scaled_lambda 60) 100 1
  lie_algebra_data_field : ∀ ω, K.circuit_decomposition_def (Z ∘ le_base K dep τ) (sc_nnreal K dep τ ω) (Θ ω) (K.scaled_lambda 60) 100 1
  lie_algebra_bound : ∀ ω, K.circuit_decomposition_def Z (coefficient_extended_true K dep τ ω) (Θ ω) (K.scaled_lambda 60) 100 1
variable {K dep τ}
def main_data_structure_main_implication_chain_2.F (R : main_data_structure_main_implication_chain_2 K dep τ) : solution_structure_valuation_derivation_core dep → integer_valued_function := R.Z ∘ le_base K dep τ
def main_data_structure_main_implication_chain_2.scaled_base_point (R : main_data_structure_main_implication_chain_2 K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.pl q).valuation_lt_r ((m : ℝ≥0) • R.y₀)
def main_data_structure_main_implication_chain_2.step_matrix_sub (R : main_data_structure_main_implication_chain_2 K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.pl q).valuation_lt_r ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure valuation_structure_valuation_core_properties (R : main_data_structure_main_implication_chain_2 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.S.W
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.growth_rate_param
  step : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ threshold_count K τ (G.partition_block.fst_2 β) → inductive_step_bounded_approximation_arrays (A := A) (q := q) R.Z ((A.pl q).valuation_lt_r ((m : ℝ≥0) • R.yp))
    (fun v => Function.update v (index_split_def K dep β (i + 1)) (v (index_split_def K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (index_split_def K dep β i)))
    (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59)
def main_data_structure_main_implication_chain_2.sieve_construction_estimates (R : main_data_structure_main_implication_chain_2 K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.Sub_scaled q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def main_data_structure_main_implication_chain_2.step_approximation_condition (R : main_data_structure_main_implication_chain_2 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  inductive_step_bounded_approximation_arrays R.Z (R.scaled_base_point q m) (recursive_polynomial_evaluation_main_implication_chain_2 K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end section_name_3

section Laws
variable (K : descent_data_structure_valuation_derivation_core_2 d n) {dep : ι → ℕ} (q : Nat.Primes) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (Λ : A.X q) (F : solution_structure_valuation_derivation_core dep → integer_valued_function)
def coefficient_growth_bound_main_implication_chain_2 (z : ι → ℤ) : Prop := ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
def coefficient_factorization_main_implication_chain_2 (z : ι → ℤ) : Prop := ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l => y l * ((q : ℕ) : ℤ) ^ algebraic_structure_data_centralizer_adjoin_approximation l
def log_distance_bound : Prop := Real.log (q : ℕ) * dist Λ shift_admissible_point.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def main_inequality_hypothesis_main_implication_chain_2 : Prop := ∀ (y : A.M.F) (e : ℝ), K.approx_condition_D y → 0 ≤ e → ultraproduct_transfer_framework.uniform_independent_approximation K.S F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -dual_weighted_def d q Λ y ≤ K.scaled_lambda 10 * K.J * norm_from_origin y.shift_by_neg_mean + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.scaled_lambda 40 * K.J
def log_bound_hypothesis (canonical_lift_to_function : solution_structure_valuation_derivation_core dep → ℝ) : Prop := ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.circuit_decomposition_def F ((N : ℝ≥0) • G.wt dep s t) y (N * K.scaled_lambda 50) 10 (K.Q ^ 10) →
  N * (K.degree_weight_finsupp canonical_lift_to_function (G.wt dep s t) - K.scaled_lambda 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.pl q).b y Λ
def distance_approximation_hypothesis : Prop := ∀ z, coefficient_factorization_main_implication_chain_2 K q algebraic_structure_data_centralizer_adjoin_approximation z →
  ∃ h : mem_gauss_valuation_set, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.scaled_lambda 10 * K.J ∧ twisted_all_steps_in_complement (transformed_process h F) (G.step_update dep z F) K.π
def optimality_condition (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.circuit_decomposition_def F (G.wt dep 0 fun β => ω (G.partition_block.fst_2 β)) x (K.scaled_lambda 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (norm_from_origin x.shift_by_neg_mean + K.scaled_lambda 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean - K.scaled_lambda 10 * K.J * norm_from_origin v.shift_by_neg_mean ≤ Real.log (q : ℕ) * (A.pl q).b v p
end Laws

structure main_data_bundle (K : descent_data_structure_valuation_derivation_core_2 d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : solution_structure_valuation_derivation_core dep → integer_valued_function
  canonical_lift_to_function : solution_structure_valuation_derivation_core dep → ℝ
  algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ
  mv : (ι → ℤ) → mem_gauss_valuation_set
  mem : q ∈ K.S.W
  atom_2 : (A.pl q).atom_2 Λ = 0
  indexed_family_indep : realizes_L F canonical_lift_to_function 0
  size : ∀ α, canonical_lift_to_function α ∈ K.S.sizes ∧ K.growth_rate_param ≤ canonical_lift_to_function α
  distance_p1X_2L : ∀ β, canonical_lift_to_function (β, true) + K.growth_rate_param ≤ canonical_lift_to_function (β, false)
  height_max_height_cardinality_instances : ∀ l, τ l * K.J ≤ algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (q : ℕ) ∧ algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (q : ℕ) ≤ 2 * K.J
  action_fixes_zero : mv 0 = 1
  twisted_step_bound : ∀ z, coefficient_growth_bound_main_implication_chain_2 K q algebraic_structure_data_centralizer_adjoin_approximation z → twisted_all_steps_in_complement (transformed_process (mv z) F) (G.step_update dep z F) K.π
  realized_L_lipschitz : log_distance_bound K q Λ
  top : main_inequality_hypothesis_main_implication_chain_2 K q Λ F
  defect_term : log_bound_hypothesis K q Λ F canonical_lift_to_function
  small : distance_approximation_hypothesis K q algebraic_structure_data_centralizer_adjoin_approximation Λ F

def modified_evaluation_map {dep : ι → ℕ} {N : ℕ} (q : ℕ) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ) (E : solution_structure_valuation_derivation_core dep → product_finite_type → ZMod N) : solution_structure_valuation_derivation_core dep → product_finite_type → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.partition_block.fst_2 β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation (G.partition_block.fst_2 β) * E (β, true) ω
abbrev uniform_subvariety_family (A : adelic_structure) (n : ℕ) (σ : Type) := ∀ P : Nat.Primes, (σ → product_finite_type → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit
def nontrivial_weight_pair {dep : ι → ℕ} (s t : partition_block dep → ℝ≥0) : Prop := (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace main_data_bundle
variable {K : descent_data_structure_valuation_derivation_core_2 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_bundle K dep τ)
abbrev good_sequence_properties (z : ι → ℤ) : Prop := coefficient_growth_bound_main_implication_chain_2 K a.q a.algebraic_structure_data_centralizer_adjoin_approximation z
def good_weight_condition (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.pl a.q).atom_2 p = 0 ∧ optimality_condition K a.q a.Λ a.F ω p ∧
  ∀ z, a.good_sequence_properties z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.scaled_lambda 10 * K.J
def valid_encoding_structure_conditional_midpoint_protocol (x : G.step_data_transference_main dep (ι → ℤ)) : Prop := a.good_sequence_properties x.y ∧ nontrivial_weight_pair x.s x.t
def relation_val (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := product_over_j d a.q (a.mv z • a.Λ) T
def weighted_subvariety_family (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (b : ℝ) : uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep) :=
  fun P E => (K.S.ζ' P (modified_evaluation_map a.q a.algebraic_structure_data_centralizer_adjoin_approximation z E) (G.wt dep s t)).step b
def growth_bounds_and_global_properties (T : A.M.Sub Unit) (U : uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.sub_module_closure_inductive T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.S.almost_every_def (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, good_polynomial_condition_approximation_framework ((P : ℕ) ^ n) a.F E (90 * K.π) → valued_lattice.join_meet_val_diff (A.red P T) (U P E) ≤ ϱ
def galois_invariance_condition (U : uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep)) : Prop := ∀ P ∈ K.S.W, P ≠ a.q → ∀ E, uniform_random_variable (fun ω α => E α ω) →
  ∀ h : mem_gauss_valuation_set, (∀ α, loc_rename h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E
structure auxiliary_construction_data where
  x : (partition_block dep → ℝ≥0) → (partition_block dep → ℝ≥0) → A.M.F
  tag_of : (partition_block dep → ℝ≥0) → (partition_block dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.finite_step_range_condition (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.cubic_dominated (x s t) ∧ K.circuit_decomposition_def a.F (G.wt dep s t) (x s t) (K.scaled_lambda 60) 100 1 ∧
    d.D (x s t) ≤ K.degree_weight_finsupp a.canonical_lift_to_function (G.wt dep s t) + K.scaled_lambda 60 * K.lam * K.J ∧ norm_from_origin (x s t).shift_by_neg_mean ≤ K.Q * K.lam ∧
    dual_weighted_def d a.q a.Λ (x s t) ≤ 2 * K.scaled_lambda 9 * K.lam * K.J
  shift_join : ∀ s t b, b * K.sig ≤ tag_of s t b ∧ tag_of s t b ≤ b * K.sig + 2 * K.scaled_lambda 4
  kernel_trivial_on_subspace : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.scaled_lambda 4 * K.J) ≤ product_over_j d a.q a.Λ ((x s t).step (tag_of s t b))
variable {a}
def auxiliary_construction_data.val (V : a.auxiliary_construction_data) (x : G.step_data_transference_main dep (ι → ℤ)) : A.M.Sub Unit :=
  witt_vector_main_existence A (a.mv x.y) ((V.x x.s x.t).step (V.tag_of x.s x.t x.β))
def auxiliary_construction_data.setoid_ker_on_subset (V : a.auxiliary_construction_data) (x : G.step_data_transference_main dep (ι → ℤ)) : uniform_subvariety_family A n (solution_structure_valuation_derivation_core dep) := a.weighted_subvariety_family x.y x.s x.t (V.tag_of x.s x.t x.β)
end main_data_bundle

end bounded_height_framework.E.scale_params
