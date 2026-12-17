import Proofs.schmidt_subspace_theorem
import Proofs.orthogonal_family_decomposition
import Proofs.bilinear_energy_pairing
import Proofs.group_action_approx_independence

open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous.scale_params
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework
open bounded_height_framework.G (partition_block is_norm_on_R2)

variable {A : adelic_structure} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure valid_dependency_structure (K : parameter_data_structure d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  dep_pos_le_n : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau_le_one : ∀ l, τ l ≤ 1
  partition_card_le : Fintype.card (partition_block dep) ≤ K.Q

def indicator_nnr {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section section_name_6
variable (K : parameter_data_structure d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

abbrev index_type_with_power : Type := partition_block dep × Fin (K.Q ^ 13 + 1)

abbrev extended_index_type_diophantine_approximation_construction : Type := index_type_with_power K dep ⊕ is_norm_on_R2 dep

def degree_bound_diophantine_approximation_construction (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1

def index_split_def (β : partition_block dep) : ℕ → extended_index_type_diophantine_approximation_construction K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)

def node_weight_diophantine_approximation_construction : extended_index_type_diophantine_approximation_construction K dep → ℝ
  | .inl x => K.scale_param_2 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.scaled_J_constant
  | .inr (_, false) => K.scale_param_2
  | .inr (_, true) => K.dist_approx

def truncated_coefficient_diophantine_approximation_construction (x : index_type_with_power K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 x.1.1) then
    indicator_nnr (G.partition_block.snd_2 x.1.1) ((x.1.2 : ℕ) + 1) x.2
  else 0

def full_weighted_coefficient : extended_index_type_diophantine_approximation_construction K dep × Fin n → ℝ≥0
  | (.inl x, j) => truncated_coefficient_diophantine_approximation_construction K dep τ (x, j)
  | (.inr _, _) => 0

def root_weighted_coefficient : extended_index_type_diophantine_approximation_construction K dep × Fin n → ℝ≥0
  | (.inl x, j) => truncated_coefficient_diophantine_approximation_construction K dep τ (x, j)
  | (.inr (β, false), j) => indicator_nnr (G.partition_block.snd_2 β) 0 j
  | (.inr (_, true), _) => 0

def promote_node : is_norm_on_R2 dep → extended_index_type_diophantine_approximation_construction K dep
  | (β, false) => index_split_def K dep β (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β))
  | (β, true) => .inr (β, true)

def terminal_weighted_coefficient (ω : ι → ℝ≥0) : is_norm_on_R2 dep × Fin n → ℝ≥0
  | ((β, true), j) =>
    if ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β) then indicator_nnr (G.partition_block.snd_2 β) (degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β)) j
    else 0
  | ((_, false), _) => 0

def extended_weighted_coefficient (ω : ι → ℝ≥0) : extended_index_type_diophantine_approximation_construction K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => terminal_weighted_coefficient K dep τ ω (x, j)

def g_interpolation_def (u : ℤ) (v : extended_index_type_diophantine_approximation_construction K dep → ℤ) : extended_index_type_diophantine_approximation_construction K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (index_split_def K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

def lifted_operator_z (z : ι → ℤ) : (extended_index_type_diophantine_approximation_construction K dep → ℤ) → extended_index_type_diophantine_approximation_construction K dep → ℤ :=
  tree_update_map (fun β : partition_block dep => promote_node K dep τ (β, false)) (fun β => .inr (β, true))
    fun β => z (G.partition_block.fst_2 β)

def lifted_operator_y (y : ι → ℤ) : (extended_index_type_diophantine_approximation_construction K dep → ℤ) → extended_index_type_diophantine_approximation_construction K dep → ℤ :=
  tree_update_map (fun β : partition_block dep => (Sum.inr (β, false) : extended_index_type_diophantine_approximation_construction K dep)) (fun β => .inr (β, true))
    fun β => y (G.partition_block.fst_2 β)

structure approximation_data_diophantine_approximation_construction where
  I : Finset pair_index_type_entropy_decomposition_determinant
  I' : Finset pair_index_type_entropy_decomposition_determinant
  Z : extended_index_type_diophantine_approximation_construction K dep → integer_field_index
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  disjoint_spans_preserved : Disjoint I I'
  depends_on_inl : ∀ x, DependsOn (Z (.inl x)) (I : Set pair_index_type_entropy_decomposition_determinant)
  depends_on_z : ∀ x, DependsOn (Z (.inr x)) (I' : Set pair_index_type_entropy_decomposition_determinant)
  indexed_family_indep : gaussian_tail_bound_condition_multivariate_polynomial_homogeneous Z (node_weight_diophantine_approximation_construction K dep) 0
  transcendence_basis : gaussian_tail_bound_condition_multivariate_polynomial_homogeneous (Z ∘ promote_node K dep τ) (node_weight_diophantine_approximation_construction K dep ∘ promote_node K dep τ) 0
  lie_algebra_data : K.representative_condition (Z ∘ Sum.inl) (truncated_coefficient_diophantine_approximation_construction K dep τ) y₀ (K.decaying_lambda 60) 100 1
  lie_algebra_data_2 : K.representative_condition Z (full_weighted_coefficient K dep τ) y₀ (K.decaying_lambda 60) 100 1
  det_power_times_gamma : K.base_good_point yp ∧ K.representative_condition Z (root_weighted_coefficient K dep τ) yp (K.decaying_lambda 60) 100 1
  lie_algebra_data_field : ∀ ω, K.representative_condition (Z ∘ promote_node K dep τ) (terminal_weighted_coefficient K dep τ ω) (Θ ω) (K.decaying_lambda 60) 100 1
  lie_algebra_bound : ∀ ω, K.representative_condition Z (extended_weighted_coefficient K dep τ ω) (Θ ω) (K.decaying_lambda 60) 100 1

variable {K dep τ}

def approximation_data_diophantine_approximation_construction.promoted_Z (R : approximation_data_diophantine_approximation_construction K dep τ) : is_norm_on_R2 dep → integer_field_index := R.Z ∘ promote_node K dep τ

def approximation_data_diophantine_approximation_construction.scaled_base_element (R : approximation_data_diophantine_approximation_construction K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q :=
  (A.pl q).scale_selection ((m : ℝ≥0) • R.y₀)

def approximation_data_diophantine_approximation_construction.scaled_weighted_element (R : approximation_data_diophantine_approximation_construction K dep τ) (q : Nat.Primes) (m : ℕ)
    (ω : ι → ℝ≥0) : A.X q :=
  (A.pl q).scale_selection ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))

structure step_condition_diophantine_approximation_construction (R : approximation_data_diophantine_approximation_construction K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.level.prime_count_in_range
  pos : 0 < m
  lo : K.scaled_J_constant - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.scaled_J_constant - K.dist_approx
  step : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ degree_bound_diophantine_approximation_construction K τ (G.partition_block.fst_2 β) →
    approximation_existence_diophantine_approximation_construction (A := A) (q := q) R.Z ((A.pl q).scale_selection ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (index_split_def K dep β (i + 1))
        (v (index_split_def K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (index_split_def K dep β i)))
      (K.π / (K.Q : ℝ) ^ 20) (m * K.decaying_lambda 59)

def approximation_data_diophantine_approximation_construction.small_residual_bound (R : approximation_data_diophantine_approximation_construction K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.Sub_scaled q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η

def approximation_data_diophantine_approximation_construction.approximation_condition_diophantine_approximation_construction (R : approximation_data_diophantine_approximation_construction K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  approximation_existence_diophantine_approximation_construction R.Z (R.scaled_base_element q m) (g_interpolation_def K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4)
    (m * (2 * (K.Q : ℝ) ^ 2 * K.lam_constant))

end section_name_6

section Laws
variable (K : parameter_data_structure d n) {dep : ι → ℕ} (q : Nat.Primes) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (Λ : A.X q)
  (F : is_norm_on_R2 dep → integer_field_index)

def bounded_by_weights (z : ι → ℤ) : Prop :=
  ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12)

def divisible_decomposition (z : ι → ℤ) : Prop :=
  ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
    z = fun l => y l * ((q : ℕ) : ℤ) ^ algebraic_structure_data_centralizer_adjoin_approximation l

def distance_bound_diophantine_approximation_construction : Prop := Real.log (q : ℕ) * dist Λ chain_of_boxes.o ≤ (K.Q : ℝ) ^ 8 * K.lam_constant * K.J

def top_level_bound : Prop :=
  ∀ (y : A.M.F) (e : ℝ), K.Q_power_good_point y → 0 ≤ e →
    group_action_approximation.uniform_approx_condition K.level F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -bilinear_lipschitz_energy.dual_function d q Λ y ≤ K.decaying_lambda 10 * K.J * norm_from_origin y.shift_by_neg_mean + (K.Q : ℝ) ^ 11 *
        K.lam_constant * K.J * e +
      K.decaying_lambda 40 * K.J

def weight_comparison_diophantine_approximation_construction (canonical_lift_to_function : is_norm_on_R2 dep → ℝ) : Prop :=
  ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.representative_condition F ((N : ℝ≥0) • G.wt dep s t) y (N * K.decaying_lambda 50) 10 (K.Q ^ 10) →
    N * (K.weighted_sum_decaying_lambda_parameters canonical_lift_to_function (G.wt dep s t) - K.decaying_lambda 9 * K.lam_constant * K.J) ≤
      Real.log (q : ℕ) * (A.pl q).b y Λ

def small_move_existence : Prop :=
  ∀ z, divisible_decomposition K q algebraic_structure_data_centralizer_adjoin_approximation z → ∃ h : exists_renaming_subgroup,
    Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.decaying_lambda 10 * K.J ∧ disagreement_probability_le (apply_function_to_family h F) (G.step_update dep z
        F) K.π

def point_optimality (ω : ι → ℝ≥0) (p : A.X q) : Prop :=
  ∀ x : A.M.F, K.representative_condition F (G.wt dep 0 fun β => ω (G.partition_block.fst_2 β)) x (K.decaying_lambda 50) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (norm_from_origin x.shift_by_neg_mean + K.decaying_lambda 10) ∧ ∀ v : A.M.F,
      Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean - K.decaying_lambda 10 * K.J * norm_from_origin v.shift_by_neg_mean ≤
        Real.log (q : ℕ) * (A.pl q).b v p

end Laws

structure construction_data_diophantine_approximation_construction (K : parameter_data_structure d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  frame : is_norm_on_R2 dep → integer_field_index
  tower_bound_b : is_norm_on_R2 dep → ℝ
  index_to_nat : ι → ℕ
  move : (ι → ℤ) → exists_renaming_subgroup
  mem : q ∈ K.level.prime_count_in_range
  atom_2 : (A.pl q).atom_2 Λ = 0
  indexed_family_indep : gaussian_tail_bound_condition_multivariate_polynomial_homogeneous frame tower_bound_b 0
  size : ∀ α, tower_bound_b α ∈ K.level.sizes ∧ K.dist_approx ≤ tower_bound_b α
  distance_p1X_2L : ∀ β, tower_bound_b (β, true) + K.dist_approx ≤ tower_bound_b (β, false)
  h_tau_k_bound : ∀ l, τ l * K.J ≤ index_to_nat l * Real.log (q : ℕ) ∧
    index_to_nat l * Real.log (q : ℕ) ≤ 2 * K.J
  move_zero_eq_zero : move 0 = 1
  move_image_compatibility : ∀ z, bounded_by_weights K q index_to_nat z →
    disagreement_probability_le (apply_function_to_family (move z) frame) (G.step_update dep z frame) K.π
  realized_L_lipschitz : distance_bound_diophantine_approximation_construction K q Λ
  top : top_level_bound K q Λ frame
  power_param : weight_comparison_diophantine_approximation_construction K q Λ frame tower_bound_b
  small : small_move_existence K q index_to_nat Λ frame

def modular_transform {dep : ι → ℕ} {N : ℕ} (q : ℕ) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (z : ι → ℤ)
    (E : is_norm_on_R2 dep → product_finite_type → ZMod N) : is_norm_on_R2 dep → product_finite_type → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.partition_block.fst_2 β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ algebraic_structure_data_centralizer_adjoin_approximation (G.partition_block.fst_2 β) * E (β, true) ω

abbrev sub_unit_condition (A : adelic_structure) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → product_finite_type → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit

def nontrivial_scaling {dep : ι → ℕ} (s t : partition_block dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace construction_data_diophantine_approximation_construction
variable {K : parameter_data_structure d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : construction_data_diophantine_approximation_construction K dep τ)

abbrev valid_params_structure (z : ι → ℤ) : Prop := bounded_by_weights K a.q a.index_to_nat z

def weight_optimality (ω : ι → ℝ≥0) : Prop :=
  ∃ p : A.X a.q, (A.pl a.q).atom_2 p = 0 ∧ point_optimality K a.q a.Λ a.frame ω p ∧
    ∀ z, a.valid_params_structure z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q : ℕ) * dist (a.move z • p) p ≤ K.decaying_lambda 10 * K.J

def valid_pair_condition_step_approximation_galois (x : G.step_data_module_map_teichmuller dep (ι → ℤ)) : Prop := a.valid_params_structure x.y ∧ nontrivial_scaling x.s x.t

def phi_function (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := bilinear_lipschitz_energy.phi_function d a.q (a.move z •
    a.Λ) T

def build_step_family (z : ι → ℤ) (s t : partition_block dep → ℝ≥0) (b : ℝ) : sub_unit_condition A n (is_norm_on_R2 dep) :=
  fun P E => (K.level.greedy_basis_prop P (modular_transform a.q a.index_to_nat z E) (G.wt dep s t)).step b

def bounded_approximation_property_step_approximation_galois (T : A.M.Sub Unit) (U : sub_unit_condition A n (is_norm_on_R2 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.sub_module_closure_inductive T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.level.def_finite_exception_set (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, approximation_by_modular_encoding ((P : ℕ) ^ n) a.frame E (90 * K.π) → valued_lattice.join_meet_val_diff (A.red P T) (U P E) ≤ ϱ

def galois_invariance_property (U : sub_unit_condition A n (is_norm_on_R2 dep)) : Prop :=
  ∀ P ∈ K.level.prime_count_in_range, P ≠ a.q → ∀ E, uniform_random_variable (fun ω α => E α ω) →
    ∀ h : exists_renaming_subgroup, (∀ α, loc_rename h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E

structure representation_data_step_approximation_galois where
  rep : (partition_block dep → ℝ≥0) → (partition_block dep → ℝ≥0) → A.M.F
  level : (partition_block dep → ℝ≥0) → (partition_block dep → ℝ≥0) → ℝ → ℤ
  finite_step_range : ∀ s t, A.finite_step_range_condition (rep s t)
  rep_spec : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.base_good_point (rep s t) ∧
    K.representative_condition a.frame (G.wt dep s t) (rep s t) (K.decaying_lambda 60) 100 1 ∧
    d.D (rep s t) ≤
      K.weighted_sum_decaying_lambda_parameters a.tower_bound_b (G.wt dep s t) + K.decaying_lambda 60 * K.lam_constant * K.J ∧
    norm_from_origin (rep s t).shift_by_neg_mean ≤ K.Q * K.lam_constant ∧
    bilinear_lipschitz_energy.dual_function d a.q a.Λ (rep s t) ≤ 2 * K.decaying_lambda 9 * K.lam_constant * K.J
  sqrt_kappa_level_bound : ∀ s t b, b * K.sqrt_kappa_prime ≤ level s t b ∧
    level s t b ≤ b * K.sqrt_kappa_prime + 2 * K.decaying_lambda 4
  h_scale_bound : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(K.decaying_lambda 4 * K.J) ≤ bilinear_lipschitz_energy.phi_function d a.q a.Λ ((rep s t).step (level s t b))

variable {a}

def representation_data_step_approximation_galois.sub_from (V : a.representation_data_step_approximation_galois) (x : G.step_data_module_map_teichmuller dep (ι → ℤ)) : A.M.Sub Unit :=
  bilinear_lipschitz_energy.group_action_on_subunit_bilinear_lipschitz_energy A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))

def representation_data_step_approximation_galois.family_from (V : a.representation_data_step_approximation_galois) (x : G.step_data_module_map_teichmuller dep (ι → ℤ)) :
    sub_unit_condition A n (is_norm_on_R2 dep) :=
  a.build_step_family x.y x.s x.t (V.level x.s x.t x.β)

end construction_data_diophantine_approximation_construction

end multivariate_polynomial_homogeneous.scale_params
