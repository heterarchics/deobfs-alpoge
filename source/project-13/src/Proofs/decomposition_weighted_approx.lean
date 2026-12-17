import Proofs.kernel_witt_frame_properties

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice update_with_edge_contributions separates_points_by_algebra_maps)
open bounded_height_framework.E.ultrafilter_data (indicator_at_offset pair_bounded_nontrivial)
open bounded_height_framework.G (partition_block is_norm_on_R2)

section
variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ)
  (τ : ι → ℝ≥0)
structure decomposition_structure_properties : Prop where
  ideal_span_implies_ker_membership : ∀ l, 1 ≤ threshold_count K τ l ∧ threshold_count K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ threshold_count K τ l ∧
      threshold_count K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  successor_map_injective : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → index_split_def K dep β i = index_split_def K dep β' i' →
      β = β' ∧ i = i'
  h_no_split_inr : ∀ β β' i, index_split_def K dep β i ≠ .inr (β', true)
  h_index_split_inl : ∀ x : index_pair_type_sieve_bilinear_intersection_axioms K dep, index_split_def K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  weight_formula : ∀ β i, i ≤ K.Q ^ 13 + 1 → S_bound K dep (index_split_def K dep β i) = K.bound_value + i * K.L
  coeff_weight_eq : ∀ β i j, i ≤ threshold_count K τ (G.partition_block.fst_2 β) → coefficient_with_base K dep τ (index_split_def K dep β i, j) = indicator_at_offset (G.partition_block.snd_2 β) i j
  opaque_zero_le : ∀ β j, index_two K dep τ (pair_def K dep τ (β, false), j) = indicator_at_offset (G.partition_block.snd_2 β) (threshold_count K τ (G.partition_block.fst_2 β)) j
  complement_indicator_relation : ∀ (β : partition_block dep) i, interleave_condition (indicator_at_offset (n := n) (G.partition_block.snd_2 β) (i + 1)) (indicator_at_offset (G.partition_block.snd_2 β) i)
  kind : (∀ β i, has_int_sieve_bilinear_intersection_axioms_3.int (index_split_def K dep β i) = false) ∧ ∀ α, has_int_sieve_bilinear_intersection_axioms_3.int (pair_def K dep τ α) = has_int_sieve_bilinear_intersection_axioms_3.int α
  fin3_embedding_injective : Function.Injective (pair_def K dep τ)
  coeff_extended_eq_true : ∀ ω, (∀ α j, coefficient_extended_true K dep τ ω (pair_def K dep τ α, j) = sc_nnreal K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (pair_def K dep τ) → coefficient_extended_true K dep τ ω x = 0
  card : Fintype.card (connected_decomposition_group_action K dep) ≤ K.Q ^ 15 ∧ Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) ≤ K.Q ^ 15 ∧
      Fintype.card (is_norm_on_R2 dep) ≤ K.Q ^ 15
  size : ∀ x, K.size_parameter_class (has_int_sieve_bilinear_intersection_axioms_3.int x) (S_bound K dep x) ∧ K.growth_rate_param ≤ S_bound K dep x
  sum : ∑ x, (coefficient_inl K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (coefficient_with_base K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (sc_nnreal K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure decomposition_compatibility_properties : Prop where
  embed_compat : ∀ z v, build_index_map K dep τ z v ∘ Prod.map (pair_def K dep τ) id =
      lift_z_with_pair K dep z (v ∘ Prod.map (pair_def K dep τ) id)
  dep_compat_3 : ∀ y v x c, lifted_integer_map K dep y v (.inl x, c) = v (.inl x, c)
  dep_compat_2 : ∀ u y v, compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ u) (lifted_integer_map K dep y v) ∘ Prod.map (pair_def K dep τ) id =
    lift_z_with_pair K dep (fun l I => y l I * u ^ threshold_count K τ l)
                     (compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ u) v ∘ Prod.map (pair_def K dep τ) id)
  dep_compat : ∀ u β, ∃ f : (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ, ∀ v, polynomial_evaluation_map_main_estimates_and_descent K dep τ u v (pair_def K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ threshold_count K τ (G.partition_block.fst_2 β) * v (.inr (β, false))
structure decomposition_weighted_sum_bounds : Prop where
  two_element_finset : weighted_distance K.S (index_two K dep τ) (coefficient_with_base K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * weighted_distance K.S (index_two K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  kernel_distance_bound : ∀ ω, weighted_distance K.S (sc_nnreal K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  weight_bound_condition_2 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    weighted_distance K.S (sc_nnreal K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.partition_block.fst_2 β)) ≤
        7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  weight_bound_4 : ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    weighted_distance K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x,
        (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def decomposition_structure_exists : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → decomposition_structure_properties K dep τ
def log_polynomial_estimate : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → decomposition_compatibility_properties K dep τ
def decomposition_weight_bounds_exist : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → decomposition_weighted_sum_bounds K dep τ
def decomposition_weighted_approximation : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : connected_decomposition_group_action K dep × Fin n → ℝ≥0,
    (∀ α j, a (pair_def K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧
        (∀ x, x.1 ∉ Set.range (pair_def K dep τ) → a x = 0) ∧
    weighted_distance K.S a 0 ≤ N * (K.Q * K.lam) ∧ N *
        (K.degree_weight_finsupp (S_bound K dep ∘ pair_def K dep τ) (G.wt dep s t) - 2 * K.scaled_lambda 10 * K.lam * K.J) ≤
      ℓ * atom_collection K.S (fun x => (a x : ℝ)) fun x => (index_two K dep τ x : ℝ)
def decomposition_nonempty_under_std : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → monomial_kind K dep τ → Nonempty (construction_data_main_estimates_and_descent K dep τ)
def divisor_power_weight_bound {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) (q : Nat.Primes) (M : A.computable_with_exp_bound) : Prop :=
  ∀ (u : A.computable_with_exp_bound) (G : ℕ), u ∣ M → normalized_norm (u ^ G) = G * normalized_norm u ∧ G * (normalized_norm u - K.S.linear_poly_t) ≤
      adjusted_log_norm q (u ^ G)
def degree_approximation_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (triangle_inequality_preserved_by_linear_functional : List (ι → ℝ≥0)) (M : A.computable_with_exp_bound), triangle_inequality_preserved_by_linear_functional.length ≤
      K.Q → M ≠ 0 →
  normalized_norm M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m ∧ divisor_power_weight_bound K q M ∧ ∀ ω ∈ triangle_inequality_preserved_by_linear_functional,
      R.sieve_construction_estimates q ω
def iterated_update_truncated_sums : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (q : Nat.Primes) (Z : connected_decomposition_group_action K dep × K.C → integer_valued_function) (pt : A.X q) (u : ℤ)
      (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ threshold_count K τ (G.partition_block.fst_2 β) →
    inductive_step_bounded_approximation_arrays Z pt (compose_phi_with_projection (update_add_multiple_main_estimates_and_descent (index_split_def K dep β (i + 1)) (index_split_def K dep β i) u)) p δ) →
  inductive_step_bounded_approximation_arrays Z pt (compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def lipschitz_group_action_bound : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → R.tower_existence_property q m ∧
  (∀ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.scaled_y0 q m) (R.scaled_y0 q m) ≤ m * (3 * K.scaled_lambda 60)) ∧
  log_distance_bound K q (R.scaled_y0 q m)
def prime_unit_zmod_and_sigma_equiv : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ) (g : exists_renaming_subgroup),
  twisted_all_steps_in_complement (transformed_process g R.Z) (canonical_choice (compose_phi_with_projection (polynomial_evaluation_map_main_estimates_and_descent K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) →
                                  K.S.independent_pair_structure R.I R.F g (10 * K.π) 1
def cardinality_iterate_bounds : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m →
      ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.prime_subgroup q).b T (R.scaled_y0 q m) ≤
      K.scaled_lambda 11 * K.J * norm_from_origin T.shift_by_neg_mean + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def s_function_inequality : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m →
  K.S.box_convex_invariant_bound_structure R.I (fun y => -A.dual_weighted_def q (R.scaled_y0 q m) y) (fun l : Fin K.j₀ => R.h l) (K.scaled_lambda 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.scaled_lambda 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def sqrt_two_power_inequality : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m →
      lower_bound_on_distance K q (R.scaled_y0 q m) R.F
def holds_main_estimates_and_descent_4 : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m →
      log_bound_property_main_estimates_and_descent K q (R.scaled_y0 q m) R.F (S_bound K dep ∘ pair_def K dep τ)
def holds_main_estimates_and_descent_5 : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m →
      approximation_existence_main_estimates_and_descent K q (fun l => m * threshold_count K τ l) (R.scaled_y0 q m) R.F
def holds_for_zero_one_weights : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → ∀ ω : ι → ℝ≥0,
      (∀ l, ω l = τ l ∨ ω l = 0) → R.sieve_construction_estimates q ω →
  optimality_property K q (R.scaled_y0 q m) R.F ω (R.step_matrix_sub q m ω)
def log_q_distance_bound_main_estimates_and_descent : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m →
      ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : exists_renaming_subgroup), (∀ l, ω l ≠ τ l → z l = 0) →
  twisted_all_steps_in_complement (transformed_process g R.Z) (canonical_choice (build_index_map K dep τ z) R.Z) K.π →
                                  Real.log (q : ℕ) * dist (g • R.step_matrix_sub q m ω) (R.step_matrix_sub q m ω) ≤ K.scaled_lambda 10 * K.J
def tau_J_bounds_and_integer_map : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_bounds_structure → monomial_kind K dep τ → ∀ (R : construction_data_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m →
      (∀ l, τ l * K.J ≤ (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → exists_renaming_subgroup, mv 0 = 1 ∧
  ∀ z, coefficient_growth_bound_sieve_bilinear_intersection_axioms K q (fun l => m * threshold_count K τ l) 2 z →
    twisted_all_steps_in_complement (transformed_process (mv z) R.Z) (canonical_choice (build_index_map K dep τ z) R.Z) K.π ∧
                                    twisted_all_steps_in_complement (transformed_process (mv z) R.F) (canonical_choice (lift_z_with_pair K dep z) R.F) K.π
def existence_of_approximant_main_estimates_and_descent : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n)
    (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → monomial_kind K dep τ → ∀ (triangle_inequality_preserved_by_linear_functional : List (ι → ℝ≥0)) (M : A.computable_with_exp_bound), triangle_inequality_preserved_by_linear_functional.length ≤ K.Q → M ≠ 0 →
  normalized_norm M ≤ K.Q * K.J →
  ∃ a : main_data_structure_sieve_bilinear_intersection_axioms_3 K dep τ, divisor_power_weight_bound K a.q M ∧ ∀ ω ∈ triangle_inequality_preserved_by_linear_functional, (∀ l, ω l = τ l ∨ ω l = 0) → a.approximation_existence_condition_submodule_approximation_existence ω

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
