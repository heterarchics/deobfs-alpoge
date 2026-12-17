import Proofs.sieve_weight_coefficient_indexing
import Proofs.key_structure_implication

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.E.sieve_parameter_context
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space bounded_height_framework.E.structure_lt_m bounded_height_framework.E.global_zeta_properties
open bounded_height_framework.G (partition_block seminorm_structure)

section
variable {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
structure dependency_structure : Prop where
  ideal_span_implies_ker_membership : ∀ l, 1 ≤ threshold_count K τ l ∧ threshold_count K τ l ≤ K.Q ^ 13 + 1 ∧ τ l * (K.Q : ℝ) ^ 13 + 1 ≤ threshold_count K τ l ∧ threshold_count K τ l ≤ τ l * (K.Q : ℝ) ^ 13 + 2
  successor_map_injective : ∀ β β' i i', i ≤ K.Q ^ 13 + 1 → i' ≤ K.Q ^ 13 + 1 → enumerate_inl_index K dep β i = enumerate_inl_index K dep β' i' → β = β' ∧ i = i'
  h_no_split_inr : ∀ β β' i, enumerate_inl_index K dep β i ≠ .inr (β', true)
  h_index_split_inl : ∀ x : index_pair_type_sieve_bilinear_intersection_axioms K dep, enumerate_inl_index K dep x.1 ((x.2 : ℕ) + 1) = .inl x
  weight_formula : ∀ β i, i ≤ K.Q ^ 13 + 1 → weight_function_sieve_bilinear_intersection_axioms K dep (enumerate_inl_index K dep β i) = K.bound_value + i * K.L
  coeff_weight_eq : ∀ β i j, i ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) → coefficient_with_base K dep τ (enumerate_inl_index K dep β i, j) = indicator_nonneg_real (G.partition_block.snd_2 β) i j
  opaque_zero_le : ∀ β j, coefficient_zero_on_inr K dep τ (lift_to_extended_index K dep τ (β, false), j) = indicator_nonneg_real (G.partition_block.snd_2 β) (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)) j
  interlacing_bounds : ∀ (β : partition_block dep) i, interleave_condition (indicator_nonneg_real (n := n) (G.partition_block.snd_2 β) (i + 1)) (indicator_nonneg_real (G.partition_block.snd_2 β) i)
  fin3_embedding_injective : Function.Injective (lift_to_extended_index K dep τ)
  coeff_extended_eq_true : ∀ ω, (∀ α j, coefficient_extended_true K dep τ ω (lift_to_extended_index K dep τ α, j) = coefficient_true_branch K dep τ ω (α, j)) ∧
    ∀ x, x.1 ∉ Set.range (lift_to_extended_index K dep τ) → coefficient_extended_true K dep τ ω x = 0
  card : Fintype.card (separating_model_data K dep) ≤ K.Q ^ 15 ∧ Fintype.card (index_pair_type_sieve_bilinear_intersection_axioms K dep) ≤ K.Q ^ 15 ∧ Fintype.card (seminorm_structure dep) ≤ K.Q ^ 15
  size : ∀ x, weight_function_sieve_bilinear_intersection_axioms K dep x ∈ K.S.sizes ∧ K.growth_rate_param ≤ weight_function_sieve_bilinear_intersection_axioms K dep x
  sum : ∑ x, (coefficient_inl K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧ ∑ x, (coefficient_with_base K dep τ x : ℝ) ≤ (K.Q : ℝ) ^ 28 ∧
    ∀ ω, ∑ x, (coefficient_true_branch K dep τ ω x : ℝ) ≤ (K.Q : ℝ) ^ 28
structure weight_compatibility_properties : Prop where
  embed_compat : ∀ z v, build_index_map K dep τ z v ∘ lift_to_extended_index K dep τ = G.apply_group_element_at_index dep z (v ∘ lift_to_extended_index K dep τ)
  dep_compat_3 : ∀ y v x, lift_z_with_sum_inr K dep y v (.inl x) = v (.inl x)
  dep_compat_2 : ∀ u y v, polynomial_evaluation_step K dep τ u (lift_z_with_sum_inr K dep y v) ∘ lift_to_extended_index K dep τ =
    G.apply_group_element_at_index dep (fun l => y l * u ^ threshold_count K τ l) (polynomial_evaluation_step K dep τ u v ∘ lift_to_extended_index K dep τ)
  dep_compat : ∀ u β, ∃ f : (index_pair_type_sieve_bilinear_intersection_axioms K dep → ℤ) → ℤ, ∀ v, polynomial_evaluation_step K dep τ u v (lift_to_extended_index K dep τ (β, false)) =
    f (v ∘ Sum.inl) + u ^ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) * v (.inr (β, false))
structure weight_bound_properties : Prop where
  two_element_finset : h_mu_property K.S (coefficient_zero_on_inr K dep τ) (coefficient_with_base K dep τ) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  all : K.L * h_mu_property K.S (coefficient_zero_on_inr K dep τ) 0 ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J / 2
  kernel_distance_bound : ∀ ω, h_mu_property K.S (coefficient_true_branch K dep τ ω) 0 ≤ 7 / 10 * (K.Q : ℝ) ^ 14 * K.lam
  weight_bound_condition_2 : ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) →
    h_mu_property K.S (coefficient_true_branch K dep τ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • G.wt dep 0 fun β => ω (G.partition_block.b_matrix_equality_from_gamma β)) ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam
  weight_bound_2 : ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    h_mu_property K.S ((N : ℝ≥0) • G.wt dep s t) 0 ≤ N * (9 / 10 * K.Q * K.lam) ∧ ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q
end

def implies_filtration_step_properties : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → dependency_structure K dep τ
def implies_weight_compatibility_properties_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → weight_compatibility_properties K dep τ
def implies_weight_bound_properties_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → weight_bound_properties K dep τ
def main_existence_of_approximation_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (ℓ : ℝ), (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ → ∃ a : separating_model_data K dep × Fin n → ℝ≥0,
    (∀ α j, a (lift_to_extended_index K dep τ α, j) = ((N : ℝ≥0) • G.wt dep s t) (α, j)) ∧ (∀ x, x.1 ∉ Set.range (lift_to_extended_index K dep τ) → a x = 0) ∧
    h_mu_property K.S a 0 ≤ N * (K.Q * K.lam) ∧ N * (K.weighted_sum_sieve_parameters_and_approximation (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ) (G.wt dep s t) - 2 * K.scaled_lambda 10 * K.lam * K.J) ≤
      ℓ * atom_collection K.S (fun x => (a x : ℝ)) fun x => (coefficient_zero_on_inr K dep τ x : ℝ)
def implies_nonempty_filtration_data_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → CoefficientData K dep τ → Nonempty (main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ)
def existence_of_good_prime : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (linear_functional_nonneg_on_metrics : List (ι → ℝ≥0)) (M : ℤ), linear_functional_nonneg_on_metrics.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) → ∃ (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ linear_functional_nonneg_on_metrics, R.sieve_construction_estimates q ω
def local_bound_propagation : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (q : Nat.Primes) (Z : separating_model_data K dep → integer_valued_function) (pt : A.X q) (u : ℤ) (p δ : ℝ),
  (∀ α, Loc (Z α)) → 0 ≤ p → 0 ≤ δ → (∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) → projector_pair_structure Z pt
    (fun v => Function.update v (enumerate_inl_index K dep β (i + 1)) (v (enumerate_inl_index K dep β (i + 1)) + u * v (enumerate_inl_index K dep β i))) p δ) →
  projector_pair_structure Z pt (polynomial_evaluation_step K dep τ u) ((K.Q : ℝ) ^ 15 * p) ((K.Q : ℝ) ^ 15 * δ)
def group_action_distance_bound_sieve_bilinear_intersection_axioms_2 : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → R.step_condition q m ∧
  (∀ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) K.π → dist (g • R.scaled_y0 q m) (R.scaled_y0 q m) ≤ m * (3 * K.scaled_lambda 60)) ∧
  log_distance_bound K q (R.scaled_y0 q m)
def near_identity_condition_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ) (g : exists_renaming_subgroup),
  bounded_prime_predicate (transformed_process g R.Z) (primrec_fst_of_tuple (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m)) R.Z) (K.π / 4) → ultraproduct_transfer_framework.independent_pair_structure K.S R.I R.F g⁻¹ (10 * K.π) 1
def main_filtration_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m →
  ultraproduct_transfer_framework.weighted_potential_structure K.S R.I (fun y => -dual_weighted_def d q (R.scaled_y0 q m) y) ((K.Q : ℝ) ^ 8 * K.lam * K.J) (K.scaled_lambda 60 * K.J) (K.J / (K.Q : ℝ) ^ 60)
def filtration_bound_F : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → lower_bound_on_linear_form K q (R.scaled_y0 q m) R.F
def filtration_bound_composed : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → weighted_log_inequality_sieve_bilinear_intersection_axioms K q (R.scaled_y0 q m) R.F (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ)
def filtration_scaled_bound : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → existence_of_step_with_bound K q (fun l => m * threshold_count K τ l) (R.scaled_y0 q m) R.F
def filtration_weighted_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → ∀ ω : ι → ℝ≥0, (∀ l, ω l = τ l ∨ ω l = 0) → R.sieve_construction_estimates q ω →
  distance_bound_condition K q (R.scaled_y0 q m) R.F ω (R.scaled_y0_plus_theta q m ω)
def filtration_distance_bound_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → ∀ (ω : ι → ℝ≥0) (z : ι → ℤ) (g : exists_renaming_subgroup), (∀ l, ω l ≠ τ l → z l = 0) →
  bounded_prime_predicate (transformed_process g R.Z) (primrec_fst_of_tuple (build_index_map K dep τ z) R.Z) K.π → Real.log (q : ℕ) * dist (g • R.scaled_y0_plus_theta q m ω) (R.scaled_y0_plus_theta q m ω) ≤ K.scaled_lambda 10 * K.J
def filtration_multiplicative_existence_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.parameter_constraints_scaled_element_existence → CoefficientData K dep τ → ∀ (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ), good_function_structure_probabilistic_independence_bounds R q m → (∀ l, τ l * K.J ≤ (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ∧
    (m * threshold_count K τ l : ℕ) * Real.log (q : ℕ) ≤ 2 * K.J) ∧ ∃ mv : (ι → ℤ) → exists_renaming_subgroup, mv 0 = 1 ∧
  ∀ z, coefficient_growth_bound_sieve_bilinear_intersection_axioms K q (fun l => m * threshold_count K τ l) z →
    bounded_prime_predicate (transformed_process (mv z) R.Z) (primrec_fst_of_tuple (build_index_map K dep τ z) R.Z) K.π ∧ bounded_prime_predicate (transformed_process (mv z) R.F) (G.apply_group_element_at_index dep z R.F) K.π
def filtration_lattice_element_existence_sieve_bilinear_intersection_axioms : Prop := ∀ {A : matroid_structure_entropy_decomposition_determinant_3} {d : entropy_structure A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (K : growth_data_sorting_network_permutation_bounds d n) (dep : ι → ℕ) (τ : ι → ℝ≥0),
  K.Std → CoefficientData K dep τ → ∀ (linear_functional_nonneg_on_metrics : List (ι → ℝ≥0)) (M : ℤ), linear_functional_nonneg_on_metrics.length ≤ K.Q → M ≠ 0 →
  |(M : ℝ)| ≤ Real.exp (K.Q * K.J) →
  ∃ a : main_data_bundle K dep τ, ¬ ((a.q : ℕ) : ℤ) ∣ M ∧ ∀ ω ∈ linear_functional_nonneg_on_metrics, (∀ l, ω l = τ l ∨ ω l = 0) → a.approximation_property_auxiliary_submodule_constructions ω

end bounded_height_framework.E.sieve_parameter_context
