import Proofs.sieve_bilinear_lift_bounds

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function realizes_L bounded_prime_predicate transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.sieve_parameter_context (primrec_fst_of_tuple flow_update good_element_structure_valuation_integral_closure_convergence)
open bounded_height_framework.E.sieve_parameter_context (indicator_nonneg_real nontrivial_weight_pair)
open bounded_height_framework.G (partition_block seminorm_structure)

structure growth_data_sorting_network_permutation_bounds (A : masking_structure) (n : ℕ) where
  S : algebraic_cocycle_data A n
  r : ℕ
  mon : Finset (Fin r) → A.main_hypotheses_bundle_automorphic_transfer_framework_2
  h_mon_empty_eq_one : mon ∅ = 1
  x : ℝ
  J : ℝ
  Q : ℕ
  π : ℝ
  μ : ℝ
  D₀ : ℝ
  D₁ : ℝ
  growth_rate_param : ℝ
  bound_value : ℝ
  ρ : ℕ
  ρ₀ : ℕ
  ρ₁ : ℕ
  k : ℕ
  j₀ : ℕ

class has_int_sieve_bilinear_intersection_axioms_2 (σ : Type) where
  int : σ → Bool
def projector_pair_structure {X : Type} [MetricSpace X] [MulAction exists_renaming_subgroup X] {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : exists_renaming_subgroup, bounded_prime_predicate (transformed_process g Z) (primrec_fst_of_tuple φ Z) p ∧ dist (g • pt) pt ≤ δ
def reindex_valuation {σ τ C : Type} (φ : (σ → ℤ) → τ → ℤ) (v : σ × C → ℤ) : τ × C → ℤ := fun l => φ (fun α => v (α, l.2)) l.1
def elementary_row_update {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
def reduced_valuation {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace growth_data_sorting_network_permutation_bounds
variable {A : masking_structure} {n : ℕ} (K : growth_data_sorting_network_permutation_bounds A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def scaled_lambda (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.main_hypotheses_bundle_automorphic_transfer_framework_2 := if b then (if I = ∅ then 1 else 0) else K.mon I
def val (c : K.C → ℤ) : A.main_hypotheses_bundle_automorphic_transfer_framework_2 := ∑ I, (c I : A.main_hypotheses_bundle_automorphic_transfer_framework_2) * K.mon I
def row_at_label (σ : Type) [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] (α : σ) (l : σ × K.C) : A.main_hypotheses_bundle_automorphic_transfer_framework_2 := if l.1 = α then K.row (has_int_sieve_bilinear_intersection_axioms_2.int α) l.2 else 0
def shifted_value {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := z l.1 + weight_complement K.x l.2
def size_bound_class (b : Bool) (z : ℝ) : Prop := if b then z = K.growth_rate_param else ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ z = K.bound_value + i * K.L
def good_sequence_condition_witness_weighted_valuation (c : ℕ) (y : A.M.F) : Prop := A.equivariant_module (c * K.ρ) (c * K.D₀) y
def cubic_dominated_by_u_approximate_embedding_pairing (y : A.M.F) : Prop := A.equivariant_module K.ρ₀ K.D₁ y
def approx_condition_D (y : A.M.F) : Prop := A.equivariant_module (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def lie_algebra_data {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.main_hypotheses_bundle_automorphic_transfer_framework_2) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.good_sequence_condition_witness_weighted_valuation c y ∧ K.S.multiplicative_homomorphism_structure Z w a y e (i * K.π) (c * K.μ)
def weighted_sum_sieve_parameters_and_approximation {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, measure_minkowski_constructions.lift_sum_formula n K.S.κ (fun j => a (α, j)) * z α

structure parameter_constraints_scaled_element_existence : Prop where
  q_lower_bound : 100 ≤ K.Q
  n_positive : 0 < n
  discriminant_n_bound : n ≤ K.Q
  U36_one_plus_U_bound : (K.Q : ℝ) ^ 60 ≤ K.J
  group_order_times_T_power_bound : (K.Q : ℝ) ^ 60 ≤ K.lam
  entropy_bound_function : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.transpose_2 ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  entropy_bound_m : K.S.entropy_bound_m ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.cubic_rational_function_identity ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.data_structure_height_bounds_and_theta_series_approximation ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  sieve_constant : 0 ≤ K.S.sieve_constant ∧ (K.Q : ℝ) ^ 20 * K.S.sieve_constant ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  jacobian_u_bound_exp : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  normalized_squared_norm : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) ≤ K.π
  span_inclusion : 1 ≤ K.growth_rate_param ∧ 0 ≤ K.S.linear_poly_t ∧ K.growth_rate_param + K.S.linear_poly_t ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.growth_rate_param + 2 * K.x * K.r ≤ K.bound_value ∧ K.bound_value ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  holds_for_small_eta : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.growth_rate_param ∧
    error_term_bound_sieve_bilinear_intersection_axioms K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  card_fin_m_fintype : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.scaled_lambda 60
  field : degree_dependent_constant A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, log_house (K.mon I) ≤ K.J / K.Q
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def one_step_existence : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → integer_valued_function), K.size_bound_class b z → realizes_L V (fun I => z + weight_complement K.x I) 0 →
  ∃ y, A.equivariant_module K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.scaled_lambda 90 * K.lam * K.J) y ∧
    K.S.multiplicative_homomorphism_structure V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.scaled_lambda 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
def small_set_annihilator : Prop := ∀ (Λ : Type) [Fintype Λ] (z : Λ → A.main_hypotheses_bundle_automorphic_transfer_framework_2), Fintype.card Λ ≤ K.Q ^ 2 → ∃ (m : A.main_hypotheses_bundle_automorphic_transfer_framework_2) (c : Λ → K.C → ℤ),
  m ≠ 0 ∧ log_house m ≤ K.J ∧ ∀ l, m * z l = K.val (c l) ∧ (z l = 0 → c l = 0) ∧
    ∀ I, |(c l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + log_house (z l))
structure Std : Prop where
  num : K.parameter_constraints_scaled_element_existence
  one : K.one_step_existence
  small_set_annihilator_2 : K.small_set_annihilator
end growth_data_sorting_network_permutation_bounds

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : has_int_sieve_bilinear_intersection_axioms_2 (seminorm_structure dep) := ⟨Prod.snd⟩
structure CoefficientData (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  dep_pos_and_le_n : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (partition_block dep) ≤ K.Q

section section_name_12
variable (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev index_pair_type_sieve_bilinear_intersection_axioms : Type := partition_block dep × Fin (K.Q ^ 13 + 1)
abbrev separating_model_data : Type := index_pair_type_sieve_bilinear_intersection_axioms K dep ⊕ seminorm_structure dep
def threshold_count (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def enumerate_inl_index (β : partition_block dep) : ℕ → separating_model_data K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)
def weight_function_sieve_bilinear_intersection_axioms : separating_model_data K dep → ℝ
  | .inl x => K.bound_value + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.bound_value
  | .inr (_, true) => K.growth_rate_param
def coefficient_inl (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma x.1.1) then indicator_nonneg_real (G.partition_block.snd_2 x.1.1) ((x.1.2 : ℕ) + 1) x.2 else 0
def coefficient_zero_on_inr : separating_model_data K dep × Fin n → ℝ≥0
  | (.inl x, j) => coefficient_inl K dep τ (x, j)
  | (.inr _, _) => 0
def coefficient_with_base : separating_model_data K dep × Fin n → ℝ≥0
  | (.inl x, j) => coefficient_inl K dep τ (x, j)
  | (.inr (β, false), j) => indicator_nonneg_real (G.partition_block.snd_2 β) 0 j
  | (.inr (_, true), _) => 0
def lift_to_extended_index : seminorm_structure dep → separating_model_data K dep
  | (β, false) => enumerate_inl_index K dep β (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β))
  | (β, true) => .inr (β, true)
def coefficient_true_branch (ω : ι → ℝ≥0) : seminorm_structure dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.partition_block.b_matrix_equality_from_gamma β) = τ (G.partition_block.b_matrix_equality_from_gamma β) then indicator_nonneg_real (G.partition_block.snd_2 β) (threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β)) j else 0
  | ((_, false), _) => 0
def coefficient_extended_true (ω : ι → ℝ≥0) : separating_model_data K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => coefficient_true_branch K dep τ ω (x, j)
def polynomial_evaluation_step (u : ℤ) (v : separating_model_data K dep → ℤ) : separating_model_data K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (enumerate_inl_index K dep x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : has_int_sieve_bilinear_intersection_axioms_2 (index_pair_type_sieve_bilinear_intersection_axioms K dep) := ⟨fun _ => false⟩
instance : has_int_sieve_bilinear_intersection_axioms_2 (separating_model_data K dep) := ⟨Sum.elim (fun _ => false) Prod.snd⟩
def build_index_map (z : ι → K.C → ℤ) : (separating_model_data K dep × K.C → ℤ) → separating_model_data K dep × K.C → ℤ :=
  reduced_valuation (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.partition_block.b_matrix_equality_from_gamma β)
def lift_z_with_sum_inr (y : ι → K.C → ℤ) : (separating_model_data K dep × K.C → ℤ) → separating_model_data K dep × K.C → ℤ :=
  reduced_valuation (fun β : partition_block dep => (Sum.inr (β, false) : separating_model_data K dep)) (fun β => .inr (β, true)) fun β => y (G.partition_block.b_matrix_equality_from_gamma β)
def lift_z_with_pair (z : ι → K.C → ℤ) : (seminorm_structure dep × K.C → ℤ) → seminorm_structure dep × K.C → ℤ :=
  reduced_valuation (fun β : partition_block dep => ((β, false) : seminorm_structure dep)) (fun β => (β, true)) fun β => z (G.partition_block.b_matrix_equality_from_gamma β)
def evaluate_z_on_dep (z : ι → K.C → ℤ) : seminorm_structure dep → seminorm_structure dep × K.C → A.main_hypotheses_bundle_automorphic_transfer_framework_2 := G.apply_group_element_at_index dep (fun l => K.val (z l)) (K.row_at_label (seminorm_structure dep))

structure main_data_structure_sieve_bilinear_intersection_axioms_2 where
  I : Finset pair_index_type_entropy_decomposition_determinant
  I' : Finset pair_index_type_entropy_decomposition_determinant
  Z : separating_model_data K dep × K.C → integer_valued_function
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → exists_renaming_subgroup
  disjoint_spans_preserved : Disjoint I I'
  depends_on_inl : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set pair_index_type_entropy_decomposition_determinant)
  depends_on_z : ∀ x c, DependsOn (Z (.inr x, c)) (I' : Set pair_index_type_entropy_decomposition_determinant)
  indexed_family_indep : realizes_L Z (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep)) 0
  transcendence_basis : realizes_L (Z ∘ Prod.map (lift_to_extended_index K dep τ) id) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep ∘ lift_to_extended_index K dep τ)) 0
  lie_algebra_data_2 : K.lie_algebra_data (Z ∘ Prod.map Sum.inl id) (K.row_at_label (index_pair_type_sieve_bilinear_intersection_axioms K dep)) (coefficient_inl K dep τ) y₀ (K.scaled_lambda 60) 100 1
  lie_algebra_data_4 : K.lie_algebra_data Z (K.row_at_label _) (coefficient_zero_on_inr K dep τ) y₀ (K.scaled_lambda 60) 100 1
  det_power_times_gamma : K.cubic_dominated_by_u_approximate_embedding_pairing yp ∧ K.lie_algebra_data Z (K.row_at_label _) (coefficient_with_base K dep τ) yp (K.scaled_lambda 60) 100 1
  lie_algebra_data_field : ∀ ω, K.lie_algebra_data (Z ∘ Prod.map (lift_to_extended_index K dep τ) id) (K.row_at_label (seminorm_structure dep)) (coefficient_true_branch K dep τ ω) (Θ ω) (K.scaled_lambda 60) 100 1
  lie_algebra_bound : ∀ ω, K.lie_algebra_data Z (K.row_at_label _) (coefficient_extended_true K dep τ ω) (Θ ω) (K.scaled_lambda 60) 100 1
  nsmul_2 : U 0 = y₀ ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧ ∀ l ≤ K.j₀, K.good_sequence_condition_witness_weighted_valuation (K.Q ^ 43) (U l) ∧
    p_adic_norm_formula (U l).is_rat_of ≤ √2 ^ l * h_mu_property K.S (coefficient_zero_on_inr K dep τ) 0 + 2 ^ l * (2 * K.scaled_lambda 60)
variable {K dep τ}
def main_data_structure_sieve_bilinear_intersection_axioms_2.F (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) : seminorm_structure dep × K.C → integer_valued_function := R.Z ∘ Prod.map (lift_to_extended_index K dep τ) id
def main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0 (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • R.y₀)
def main_data_structure_sieve_bilinear_intersection_axioms_2.scaled_y0_plus_theta (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure good_function_structure_probabilistic_independence_bounds (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.growth_rate_param
  step : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ threshold_count K τ (G.partition_block.b_matrix_equality_from_gamma β) → projector_pair_structure (X := A.X q) R.Z ((A.filter_add_step q).nonunit_iff_valuation_lt_one ((m : ℝ≥0) • R.yp))
    (reindex_valuation (elementary_row_update (enumerate_inl_index K dep β (i + 1)) (enumerate_inl_index K dep β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59)
  merge : ∀ l < K.j₀, A.B.vec_single_of_vanishing q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.vec_single_of_vanishing q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def main_data_structure_sieve_bilinear_intersection_axioms_2.sieve_construction_estimates (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.vec_single_of_vanishing q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def main_data_structure_sieve_bilinear_intersection_axioms_2.step_condition (R : main_data_structure_sieve_bilinear_intersection_axioms_2 K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  projector_pair_structure R.Z (R.scaled_y0 q m) (reindex_valuation (polynomial_evaluation_step K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end section_name_12

section Laws
variable (K : growth_data_sorting_network_permutation_bounds A n) {dep : ι → ℕ} (q : Nat.Primes) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (Λ : A.X q) (F : seminorm_structure dep × K.C → integer_valued_function)
def coefficient_growth_bound_sieve_bilinear_intersection_axioms (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
def coefficient_factorization_sieve_bilinear_intersection_axioms (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ, (∀ l I, |(y l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ algebraic_structure_data_centralizer_adjoin_approximation l
def log_distance_bound : Prop := Real.log (q : ℕ) * dist Λ chain_of_boxes.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def lower_bound_on_linear_form : Prop := ∀ (y : A.M.F) (e : ℝ), K.approx_condition_D y → 0 ≤ e → K.S.algebraic_element_condition F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.dual_weighted_def q Λ y ≤ K.scaled_lambda 10 * K.J * p_adic_norm_formula y.is_rat_of + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.scaled_lambda 40 * K.J
def weighted_log_inequality_sieve_bilinear_intersection_axioms (canonical_lift_to_function : seminorm_structure dep → ℝ) : Prop := ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.lie_algebra_data F (K.row_at_label (seminorm_structure dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.scaled_lambda 50) 10 (K.Q ^ 10) →
  N * (K.weighted_sum_sieve_parameters_and_approximation canonical_lift_to_function (G.wt dep s t) - K.scaled_lambda 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.filter_add_step q).b y Λ
def existence_of_step_with_bound : Prop := ∀ z, coefficient_factorization_sieve_bilinear_intersection_axioms K q algebraic_structure_data_centralizer_adjoin_approximation z →
  ∃ h : exists_renaming_subgroup, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.scaled_lambda 10 * K.J ∧ bounded_prime_predicate (transformed_process h F) (primrec_fst_of_tuple (lift_z_with_pair K dep z) F) K.π
def distance_bound_condition (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.lie_algebra_data F (K.row_at_label (seminorm_structure dep)) (G.wt dep 0 fun β => ω (G.partition_block.b_matrix_equality_from_gamma β)) x (K.scaled_lambda 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (p_adic_norm_formula x.is_rat_of + K.scaled_lambda 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.filter_add_step q).b v Λ + K.J * fin_sum_inclusion v.is_rat_of x.is_rat_of - K.scaled_lambda 10 * K.J * p_adic_norm_formula v.is_rat_of ≤ Real.log (q : ℕ) * (A.filter_add_step q).b v p
end Laws

structure main_data_bundle (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : seminorm_structure dep × K.C → integer_valued_function
  canonical_lift_to_function : seminorm_structure dep → ℝ
  algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ
  mv : (ι → K.C → ℤ) → exists_renaming_subgroup
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  atom_2 : (A.filter_add_step q).atom_2 Λ = 0
  indexed_family_indep : realizes_L F (K.shifted_value canonical_lift_to_function) 0
  size : ∀ α, K.size_bound_class α.2 (canonical_lift_to_function α) ∧ K.growth_rate_param ≤ canonical_lift_to_function α
  max_bound_bounded_arithmetic_instances_3_2 : ∀ l, τ l * K.J ≤ algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (q : ℕ) ∧ algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (q : ℕ) ≤ 2 * K.J
  action_fixes_zero : mv 0 = 1
  twisted_step_bound : ∀ z, coefficient_growth_bound_sieve_bilinear_intersection_axioms K q algebraic_structure_data_centralizer_adjoin_approximation 2 z → bounded_prime_predicate (transformed_process (mv z) F) (primrec_fst_of_tuple (lift_z_with_pair K dep z) F) K.π
  minimizer_stability : log_distance_bound K q Λ
  top : lower_bound_on_linear_form K q Λ F
  power_param : weighted_log_inequality_sieve_bilinear_intersection_axioms K q Λ F canonical_lift_to_function
  small : existence_of_step_with_bound K q algebraic_structure_data_centralizer_adjoin_approximation Λ F

abbrev uniform_submodule_family (K : growth_data_sorting_network_permutation_bounds A n) (dep : ι → ℕ) := ∀ P : A.e7_structure, zmod_equidistribution_main A n P (seminorm_structure dep × K.C) → (A.lift_zmod_equidistribution_approximation P).M.Sub Unit
def construct_submodule_family (K : growth_data_sorting_network_permutation_bounds A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : partition_block dep → ℝ≥0) (b : ℝ) : uniform_submodule_family K dep :=
  fun P E => (K.S.scaled_y0 (evaluate_z_on_dep K dep z) (G.wt dep s t) P E).step b
def submodule_invariance {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} (U : uniform_submodule_family K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, proper_analytic_action_data (fun ω α => E α ω) →
  ∀ h : exists_renaming_subgroup, (∀ α, loc_action h (E α) = E α) → ((A.lift_zmod_equidistribution_approximation P).act.hom h).app Unit (U P E) = U P E

namespace main_data_bundle
variable {K : growth_data_sorting_network_permutation_bounds A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_bundle K dep τ)
abbrev good_sequence_properties (z : ι → K.C → ℤ) : Prop := coefficient_growth_bound_sieve_bilinear_intersection_axioms K a.q a.algebraic_structure_data_centralizer_adjoin_approximation 1 z
def approximation_property_auxiliary_submodule_constructions (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.filter_add_step a.q).atom_2 p = 0 ∧ distance_bound_condition K a.q a.Λ a.F ω p ∧
  ∀ z, a.good_sequence_properties z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.scaled_lambda 10 * K.J
def base_change_data (x : G.step_data_transference_main dep (ι → K.C → ℤ)) : Prop := a.good_sequence_properties x.y ∧ nontrivial_weight_pair x.s x.t
def evaluated_function (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.epsilon_lift a.q (a.mv z • a.Λ) T
def growth_bounds_and_global_properties (T : A.M.Sub Unit) (U : uniform_submodule_family K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.sub_module_closure_inductive T ∧ -A.degree_2 T + 4 ≤ c * K.D₀ ∧ K.S.weight_exception_sum_bound (c * K.μ) fun P =>
    ∀ E, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → valued_lattice.D1_lt_d (A.truncated_composition_in_kernel P T) (U P E) ≤ ϱ
structure auxiliary_structure_auxiliary_submodule_constructions where
  x : (partition_block dep → ℝ≥0) → (partition_block dep → ℝ≥0) → A.M.F
  tag_of : (partition_block dep → ℝ≥0) → (partition_block dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.finite_step_range_condition (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.cubic_dominated_by_u_approximate_embedding_pairing (x s t) ∧ K.lie_algebra_data a.F (K.row_at_label (seminorm_structure dep)) (G.wt dep s t) (x s t) (K.scaled_lambda 60) 100 1 ∧
    A.D (x s t) ≤ K.weighted_sum_sieve_parameters_and_approximation a.canonical_lift_to_function (G.wt dep s t) + K.scaled_lambda 60 * K.lam * K.J ∧ p_adic_norm_formula (x s t).is_rat_of ≤ K.Q * K.lam ∧
    A.dual_weighted_def a.q a.Λ (x s t) ≤ 2 * K.scaled_lambda 9 * K.lam * K.J
  holds_for_small_eta : ∀ s t b, b * K.sig ≤ tag_of s t b ∧ tag_of s t b ≤ b * K.sig + 2 * K.scaled_lambda 4
  exists_intermediate_set : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.scaled_lambda 4 * K.J) ≤ A.epsilon_lift a.q a.Λ ((x s t).step (tag_of s t b))
variable {a}
def auxiliary_structure_auxiliary_submodule_constructions.val (V : a.auxiliary_structure_auxiliary_submodule_constructions) (x : G.step_data_transference_main dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.act_on_subgroup (a.mv x.y) ((V.x x.s x.t).step (V.tag_of x.s x.t x.β))
def auxiliary_structure_auxiliary_submodule_constructions.submodule_family_from_aux (V : a.auxiliary_structure_auxiliary_submodule_constructions) (x : G.step_data_transference_main dep (ι → K.C → ℤ)) : uniform_submodule_family K dep := construct_submodule_family K x.y x.s x.t (V.tag_of x.s x.t x.β)
end main_data_bundle

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.main_estimates_and_descent
