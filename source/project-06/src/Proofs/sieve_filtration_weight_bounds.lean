import Proofs.sieve_kernel_carry_frame

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.ultrafilter_data (canonical_choice flow_update separates_points_by_algebra_maps)
open bounded_height_framework.E.ultrafilter_data (indicator_nonneg_real nontrivial_weight_pair)
open bounded_height_framework.G (partition_block almost_commutes_with_matrix)

section
variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure dependency_structure : Prop where
  ideal_span_implies_ker_membership : ∀ l, 1 ≤ threshold_count K τ l ∧ threshold_count K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ threshold_count K τ l ∧ threshold_count K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  successor_map_injective : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → enumerate_inl_index K dep β i = enumerate_inl_index K dep β' i' → β = β' ∧ i = i'
  h_no_split_inr : ∀ β β' i, enumerate_inl_index K dep β i ≠ .inr (β', true)
  h_index_split_inl : ∀ x : index_pair_type_sieve_bilinear_intersection_axioms K dep, enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  weight_formula : ∀ β i, i ≤ K.Q ^ 13 + 1 → weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep β i) = K.bound_value + i * K.L
  coeff_weight_eq : ∀ β i j, i ≤ threshold_count K τ (G.partition_block.fst_2 β) → coefficient_with_base K dep τ (enumerate_inl_index K dep β i, j) = indicator_nonneg_real (G.partition_block.snd_2 β) i j
  opaque_zero_le : ∀ β j, coefficient_zero_on_inr K dep τ (lift_to_extended_index K dep τ (β, false), j) = indicator_nonneg_real (G.partition_block.snd_2 β) (threshold_count K τ (G.partition_block.fst_2 β)) j
  false_true_indicator_interleave : ∀ (β : partition_block dep) i, interleave_condition (indicator_nonneg_real (n := n) (G.partition_block.snd_2 β) (i + 1)) (indicator_nonneg_real (G.partition_block.snd_2 β) i)
  kind : (∀ β i, has_int_sieve_bilinear_intersection_axioms_2.int (enumerate_inl_index K dep β i) = false) ∧ ∀ α, has_int_sieve_bilinear_intersection_axioms_2.int (lift_to_extended_index K dep τ α) = has_int_sieve_bilinear_intersection_axioms_2.int α
  fin3_embedding_injective : Function.Injective (lift_to_extended_index K dep τ)
  coeff_extended_eq_true : ∀ ω, (∀ α j, coefficient_extended_true K dep τ ω (lift_to_extended_index K dep τ α, j) = coefficient_true_branch K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (lift_to_extended_index K dep τ) → coefficient_extended_true K dep τ ω x = 0
  card : Fintype.card (extended_index_type_sieve_bilinear_intersection_axioms K dep) ≤ K.Q ^ 15 ∧ Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) ≤ K.Q ^ 15 ∧ Fintype.card (almost_commutes_with_matrix dep) ≤ K.Q ^ 15
  size : ∀ x, K.size_bound_class (has_int_sieve_bilinear_intersection_axioms_2.int x) (weight_function_sieve_bilinear_intersection_axioms K dep x) ∧ K.growth_rate_param ≤ weight_function_sieve_bilinear_intersection_axioms K dep x
  sum : ∑ x, (coefficient_inl K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (coefficient_with_base K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (coefficient_true_branch K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure weight_compatibility_properties : Prop where
  embed_compat : ∀ z v, build_index_map K dep τ z v ∘ Prod.map (lift_to_extended_index K dep τ) id = lift_z_with_pair K dep z (v ∘ Prod.map (lift_to_extended_index K dep τ) id)
  dep_compat_3 : ∀ y v x c, lift_z_with_sum_inr K dep y v (.inl x, c) = v (.inl x, c)
  dep_compat_2 : ∀ u y v, reindex_valuation (polynomial_evaluation_step K dep τ u) (lift_z_with_sum_inr K dep y v) ∘ Prod.map (lift_to_extended_index K dep τ) id =
    lift_z_with_pair K dep (fun l I => y l I * u ^ threshold_count K τ l) (reindex_valuation (polynomial_evaluation_step K dep τ u) v ∘ Prod.map (lift_to_extended_index K dep τ) id)
  dep_compat : ∀ u β, ∃ f : (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ, ∀ v, polynomial_evaluation_step K dep τ u v (lift_to_extended_index K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ threshold_count K τ (G.partition_block.fst_2 β) * v (.inr (β, false))
structure weight_bound_properties : Prop where
  two_element_finset : kernel_induced_distance K.S (coefficient_zero_on_inr K dep τ) (coefficient_with_base K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * kernel_induced_distance K.S (coefficient_zero_on_inr K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  kernel_distance_bound : ∀ ω, kernel_induced_distance K.S (coefficient_true_branch K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  weight_bound_condition_2 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    kernel_induced_distance K.S (coefficient_true_branch K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.partition_block.fst_2 β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  weight_bound_2 : ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    kernel_induced_distance K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def implies_filtration_step_properties : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → dependency_structure K dep τ
def implies_weight_compatibility_properties_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → weight_compatibility_properties K dep τ
def implies_weight_bound_properties_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → weight_bound_properties K dep τ
def main_existence_of_approximation_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : extended_index_type_sieve_bilinear_intersection_axioms K dep × Fin n → ℝ≥0,
    (∀ α j, a (lift_to_extended_index K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (lift_to_extended_index K dep τ) → a x = 0) ∧
    kernel_induced_distance K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.weighted_sum_sieve_parameters_and_approximation (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ) (G.wt dep s t) - 2 * K.scaled_lambda 10 * K.lam * K.J) ≤
      ℓ * atom_collection K.S (fun x => (a x : ℝ)) fun x => (coefficient_zero_on_inr K dep τ x : ℝ)
def implies_nonempty_filtration_data_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → weighted_shape_condition K dep τ → Nonempty (main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ)
def divisor_height_bound_sieve_bilinear_intersection_axioms {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n) (q : Nat.Primes) (M : A.computable_with_exp_bound) : Prop :=
  ∀ (u : A.computable_with_exp_bound) (G : ℕ), u ∣ M → local_height_weight (u ^ G) = G * local_height_weight u ∧ G * (local_height_weight u - K.S.linear_poly_t) ≤ adjusted_log_norm q (u ^ G)
def existence_of_good_prime : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (triangle_inequality_preserved_by_linear_functional : List (ι → ℝ≥0)) (M : A.computable_with_exp_bound), triangle_inequality_preserved_by_linear_functional.length ≤ K.Q → M ≠ 0 →
  local_height_weight M ≤ K.Q * K.J → ∃ (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m ∧ divisor_height_bound_sieve_bilinear_intersection_axioms K q M ∧ ∀ ω ∈ triangle_inequality_preserved_by_linear_functional, R.sieve_construction_estimates q ω
def local_bound_propagation : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (q : Nat.Primes) (Z : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → integer_valued_function) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ threshold_count K τ (G.partition_block.fst_2 β) →
    inductive_step_bounded_approximation_arrays Z pt (reindex_valuation (elementary_row_update (enumerate_inl_index K dep β (i + 1)) (enumerate_inl_index K dep β i) u)) p δ) →
  inductive_step_bounded_approximation_arrays Z pt (reindex_valuation (polynomial_evaluation_step K dep τ u)) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def group_action_distance_bound_sieve_bilinear_intersection_axioms_2 : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → R.step_condition q m ∧
  (∀ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g (R.Z ∘ Prod.map Sum.inl id)) (R.Z ∘ Prod.map Sum.inl id) K.π →
    dist (g • R.scaled_y0 q m) (R.scaled_y0 q m) ≤ m * (3 * K.scaled_lambda 60)) ∧
  log_distance_bound K q (R.scaled_y0 q m)
def near_identity_condition_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ) (g : exists_renaming_subgroup),
  twisted_all_steps_in_complement (transformed_process g R.Z) (canonical_choice (reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m))) R.Z) (K.π / 4) → K.S.independent_pair_structure R.I R.F g (10 * K.π) 1
def logarithmic_height_inequality_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → ∀ (T : A.M.F) (ε : ℝ), 0 ≤ ε →
  (∀ l < K.j₀, dist T (R.h l • T) ≤ ε) →
  Real.log (q : ℕ) * (A.prime_subgroup q).b T (R.scaled_y0 q m) ≤ K.scaled_lambda 11 * K.J * poly_resultant T.shift_by_neg_mean + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε
def main_filtration_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m →
  K.S.weighted_potential_structure R.I (fun y => -A.dual_weighted_def q (R.scaled_y0 q m) y) (fun l : Fin K.j₀ => R.h l) (K.scaled_lambda 11 * K.J)
    ((K.Q : ℝ) ^ 10 * K.lam * K.J) (K.scaled_lambda 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def filtration_bound_F : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → lower_bound_on_linear_form K q (R.scaled_y0 q m) R.F
def filtration_bound_composed : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → weighted_log_inequality_sieve_bilinear_intersection_axioms K q (R.scaled_y0 q m) R.F (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ)
def filtration_scaled_bound : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → existence_of_step_with_bound K q (fun l => m * threshold_count K τ l) (R.scaled_y0 q m) R.F
def filtration_weighted_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.sieve_construction_estimates q ω →
  distance_bound_condition K q (R.scaled_y0 q m) R.F ω (R.scaled_y0_plus_theta q m ω)
def filtration_distance_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → ∀ (ω : ι → ℝ≥0) (z : ι → K.C → ℤ) (g : exists_renaming_subgroup), (∀ l, ω l ≠ τ l → z l = 0) →
  twisted_all_steps_in_complement (transformed_process g R.Z) (canonical_choice (build_index_map K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.scaled_y0_plus_theta q m ω) (R.scaled_y0_plus_theta q m ω) ≤ K.scaled_lambda 10 * K.J
def filtration_multiplicative_existence_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → weighted_shape_condition K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → (∀ l, τ l * K.J ≤ (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → K.C → ℤ) → exists_renaming_subgroup, mv 0 = 1 ∧
  ∀ z, coefficient_growth_bound_sieve_bilinear_intersection_axioms K q (fun l => m * threshold_count K τ l) 2 z →
    twisted_all_steps_in_complement (transformed_process (mv z) R.Z) (canonical_choice (build_index_map K dep τ z) R.Z) K.π ∧ twisted_all_steps_in_complement (transformed_process (mv z) R.F) (canonical_choice (lift_z_with_pair K dep z) R.F) K.π
def filtration_lattice_element_existence_sieve_bilinear_intersection_axioms : Prop := ∀ {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → weighted_shape_condition K dep τ → ∀ (triangle_inequality_preserved_by_linear_functional : List (ι → ℝ≥0)) (M : A.computable_with_exp_bound), triangle_inequality_preserved_by_linear_functional.length ≤ K.Q → M ≠ 0 →
  local_height_weight M ≤ K.Q * K.J →
  ∃ a : main_data_bundle K dep τ, divisor_height_bound_sieve_bilinear_intersection_axioms K a.q M ∧ ∀ ω ∈ triangle_inequality_preserved_by_linear_functional, (∀ l, ω l = τ l ∨ ω l = 0) → a.approximation_property_auxiliary_submodule_constructions ω

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
