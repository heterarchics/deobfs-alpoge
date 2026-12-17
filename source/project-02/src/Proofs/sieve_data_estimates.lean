import Proofs.sieve_bilinear_independence
import Proofs.different_kahler_approximation

open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space NumberField height_bound_monomial_system
open bounded_height_framework.E (integer_valued_function transcendence_basis_structure twisted_all_steps_in_complement transformed_process good_polynomial_condition_approximation_framework)
open bounded_height_framework.E.scale_params (canonical_choice flow_update separates_points_by_algebra_maps)
open bounded_height_framework.E.scale_params (indicator_nonneg_real nontrivial_weight_pair)
open bounded_height_framework.G (partition_block is_norm_on_R2)

structure valuation_system_axioms (A : masking_structure) (n : ℕ) where
  S : algebraic_cocycle_data A n
  r : ℕ
  mon : Finset (Fin r) → A.computable_with_exp_bound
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
def inductive_step_bounded_approximation_arrays {X : Type} [MetricSpace X] [MulAction exists_renaming_subgroup X] {σ : Type} [Fintype σ] (Z : σ → integer_valued_function) (pt : X) (φ : (σ → ℤ) → σ → ℤ)
    (p δ : ℝ) : Prop := ∃ g : exists_renaming_subgroup, twisted_all_steps_in_complement (transformed_process g Z) (canonical_choice φ Z) p ∧ dist (g • pt) pt ≤ δ
def extend_value_with_phi {σ : Type} {r : ℕ} (φ : (σ → ℤ) → σ → ℤ) (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => if l.2 = ∅ then φ (fun α => v (α, ∅)) l.1 else v l
def elementary_row_update {σ : Type} [DecidableEq σ] (α γ : σ) (u : ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + u * v γ)
def reduced_valuation {B σ : Type} {r : ℕ} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → Finset (Fin r) → ℤ)
    (v : σ × Finset (Fin r) → ℤ) : σ × Finset (Fin r) → ℤ :=
  fun l => v l + ∑ β, if top β = l.1 then c β l.2 * v (bot β, ∅) else 0

namespace valuation_system_axioms
variable {A : masking_structure} {n : ℕ} (K : valuation_system_axioms A n)
abbrev C : Type := Finset (Fin K.r)
def lam : ℝ := K.S.lam
def scaled_lambda (i : ℕ) : ℝ := K.S.lam / (K.Q : ℝ) ^ i
def L : ℝ := K.J / (K.Q : ℝ) ^ 13
def sig : ℝ := √K.S.κ
def row (b : Bool) (I : K.C) : A.computable_with_exp_bound := if b then (if I = ∅ then 1 else 0) else K.mon I
def val (c : K.C → ℤ) : A.computable_with_exp_bound := ∑ I, (c I : A.computable_with_exp_bound) * K.mon I
def row_at_label (σ : Type) [DecidableEq σ] [has_int_sieve_bilinear_intersection_axioms_2 σ] (α : σ) (l : σ × K.C) : A.computable_with_exp_bound := if l.1 = α then K.row (has_int_sieve_bilinear_intersection_axioms_2.int α) l.2 else 0
def sqrt_2 (I : K.C) : ℝ := if I = ∅ then 0 else K.x
def r₀ : ℕ := ⌈2 * K.x / K.L⌉₊
def shifted_value {σ : Type} (z : σ → ℝ) (l : σ × K.C) : ℝ := max K.growth_rate_param (z l.1 - K.sqrt_2 l.2)
def has_nat_size (b : Bool) (z : ℝ) : Prop :=
  (b = true ∧ z = K.growth_rate_param) ∨ ∃ i : ℕ, i ≤ K.Q ^ 13 + 1 ∧ (b = false → K.r₀ ≤ i) ∧ z = K.bound_value + i * K.L
def lemma_nat_inequality (t : ℝ) (I : K.C) : ℝ := if 3 * K.x ≤ t then K.J / (K.Q : ℝ) ^ 12 - K.sqrt_2 I else -3 * K.J
def good_sequence_condition_witness_weighted_valuation (c : ℕ) (y : A.M.F) : Prop := A.equivariant_module (c * K.ρ) (c * K.D₀) y
def cubic_dominated (y : A.M.F) : Prop := A.equivariant_module K.ρ₀ K.D₁ y
def approx_condition_D (y : A.M.F) : Prop := A.equivariant_module (K.Q ^ 10 * K.ρ) ((K.Q : ℝ) ^ 10 * K.ρ * K.D₀) y
def circuit_decomposition_def {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] (Z : 𝒜 → integer_valued_function) (w : σ → 𝒜 → A.computable_with_exp_bound) (a : σ × Fin n → ℝ≥0)
    (y : A.M.F) (e : ℝ) (i c : ℕ) : Prop := K.good_sequence_condition_witness_weighted_valuation c y ∧ K.S.multiplicative_homomorphism_structure Z w a y e (i * K.π) (c * K.μ)
def weighted_sum_sieve_parameters_and_approximation {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) : ℝ := ∑ α, measure_minkowski_constructions.top_val n K.S.κ (fun j => a (α, j)) * z α

structure arithmetic_intersection_structure : Prop where
  q_lower_bound : 100 ≤ K.Q
  n_positive : 0 < n
  n_le_g : n ≤ K.Q
  U36_one_plus_U_bound : (K.Q : ℝ) ^ 60 ≤ K.J
  group_order_times_T_power_bound : (K.Q : ℝ) ^ 60 ≤ K.lam
  sum_lo_sq_times : K.lam ^ 2 / 3 ≤ K.S.κ ∧ K.S.κ ≤ 2 / 5 * K.lam ^ 2
  tr : K.S.sqrt_eight_lambda_eta ≤ 1 / (K.Q : ℝ) ^ 60 ∧ K.S.η ≤ 1 / (K.Q : ℝ) ^ 60
  entropy_bound_m : K.S.entropy_bound_m ≤ K.J / (K.Q : ℝ) ^ 60
  low : K.Q ^ 200 * K.ρ ≤ K.S.quadratic_fourier_condition ∧ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ ≤ K.S.hensel_lift_main ∧ K.J ≤ K.D₀ ∧ K.lam ≤ K.ρ
  sieve_constant : 0 ≤ K.S.sieve_constant ∧ (K.Q : ℝ) ^ 20 * K.S.sieve_constant ≤ K.μ ∧ (K.Q : ℝ) ^ 20 * (K.ρ * K.D₀) ≤ K.S.η * K.μ
  lemma_nat_inequality : (K.Q : ℝ) ^ 60 * K.μ < K.S.card
  normalized_squared_norm : 0 < K.π ∧ (K.Q : ℝ) ^ 80 * 2 ^ K.r * Real.exp (n * K.S.linear_poly_t - K.growth_rate_param) ≤ K.π
  root_in_subfield : 1 ≤ K.growth_rate_param ∧ 0 ≤ K.S.linear_poly_t ∧ K.growth_rate_param + K.S.linear_poly_t ≤ K.J / (K.Q : ℝ) ^ 60 ∧
    K.J / (K.Q : ℝ) ^ 12 + 3 * K.growth_rate_param ≤ K.bound_value ∧ K.bound_value ≤ 2 * (K.J / (K.Q : ℝ) ^ 12) ∧ 0 ≤ K.x
  shift_join : ∀ P ∈ K.S.W, K.lam ^ 3 ≤ (P.1 : ℕ) ∧ ((P.1 : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  nodes : K.Q ^ 122 ≤ K.k ∧ K.k * K.ρ₀ ≤ K.ρ ∧ K.k * K.D₁ ≤ K.D₀ ∧ 2 * K.k < K.S.pmin ∧ (K.k : ℝ) ≤ Real.exp K.growth_rate_param ∧
    error_term_bound_sieve_bilinear_intersection_axioms K.S.c₀ K.k K.ρ₀ K.k ≤ K.J ∧ 20 * (K.ρ : ℝ) ^ 2 * K.J ≤ K.D₀ ∧ (K.ρ : ℝ) ≤ K.J
  card_is_finite : K.Q ^ 45 * K.ρ₁ ≤ K.ρ₀ ∧ 1 ≤ K.ρ₁ ∧ (K.Q : ℝ) ^ 30 * K.lam ^ 2 * K.J ≤ K.D₁ ∧ 6 * √(K.ρ₀ : ℝ) ≤ K.scaled_lambda 60
  field : degree_dependent_constant A.F ≤ K.J ∧ (K.r : ℝ) ≤ K.J / K.Q ∧ ∀ I, log_house (K.mon I) ≤ K.sqrt_2 I
  flat : 3 * K.x ≤ m3_bound_coefficient n A.F ∧ 3 * K.x ≤ K.J
  depth : K.Q ^ 42 ≤ 2 ^ K.j₀ ∧ 2 ^ K.j₀ ≤ 2 * K.Q ^ 42 ∧ K.j₀ ≤ K.Q ^ 2
def one_step_existence : Prop := ∀ (b : Bool) (z : ℝ) (j : Fin n) (V : K.C → integer_valued_function), K.has_nat_size b z →
  transcendence_basis_structure V (fun I => max K.growth_rate_param (z - K.sqrt_2 I)) 0 →
  ∃ y, A.equivariant_module K.ρ₁ (((j : ℕ) + 1) * K.S.κ * z + K.scaled_lambda 90 * K.lam * K.J) y ∧
    K.S.multiplicative_homomorphism_structure V (fun _ : Unit => K.row b) (Pi.single ((), j) 1) y (K.scaled_lambda 90) (100 * K.π) (K.μ / (K.Q : ℝ) ^ 20)
def small_set_annihilator : Prop := ∀ (y : A.computable_with_exp_bound) (z : ℝ), approximation_by_surjective_eval n y → log_house y ≤ z → 2 * K.x ≤ z → ∃ c : K.C → ℤ, y = K.val c ∧
  (y = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ Real.exp (z + K.J / (K.Q : ℝ) ^ 13 - K.x)
structure Std : Prop where
  num : K.arithmetic_intersection_structure
  one : K.one_step_existence
  small_set_annihilator_2 : K.small_set_annihilator
end valuation_system_axioms

variable {A : masking_structure} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance {dep : ι → ℕ} : has_int_sieve_bilinear_intersection_axioms_2 (is_norm_on_R2 dep) := ⟨Prod.snd⟩
structure hyperbolic_graph_data (K : valuation_system_axioms A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  dep_pos_and_le_n : ∀ l, 0 < dep l ∧ dep l ≤ n
  tau : ∀ l, τ l ≤ 1
  card : Fintype.card (partition_block dep) ≤ K.Q

section section_name_8
variable (K : valuation_system_axioms A n) (dep : ι → ℕ) (τ : ι → ℝ≥0)
abbrev index_pair_type_sieve_bilinear_intersection_axioms : Type := partition_block dep × Fin (K.Q ^ 13 + 1)
abbrev extended_index_type_sieve_bilinear_intersection_axioms : Type := index_pair_type_sieve_bilinear_intersection_axioms K dep ⊕ is_norm_on_R2 dep
def threshold_count (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1
def top (l : ι) : ℕ := max (threshold_count K τ l) K.r₀
def index_split_def (β : partition_block dep) : ℕ → extended_index_type_sieve_bilinear_intersection_axioms K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ (top K τ (G.partition_block.fst_2 β) - (i + 1)))
def weight_function_sieve_bilinear_intersection_axioms : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℝ
  | .inl x => K.bound_value + ((top K τ (G.partition_block.fst_2 x.1) - x.2 : ℕ) : ℝ) * K.L
  | .inr (_, false) => K.bound_value
  | .inr (_, true) => K.growth_rate_param
def coefficient_inl (x : index_pair_type_sieve_bilinear_intersection_axioms K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) < top K τ (G.partition_block.fst_2 x.1.1) then indicator_nonneg_real (G.partition_block.snd_2 x.1.1) (top K τ (G.partition_block.fst_2 x.1.1) - x.1.2) x.2 else 0
def coefficient_zero_on_inr : extended_index_type_sieve_bilinear_intersection_axioms K dep × Fin n → ℝ≥0
  | (.inl x, j) => coefficient_inl K dep τ (x, j)
  | (.inr _, _) => 0
def coefficient_with_base : extended_index_type_sieve_bilinear_intersection_axioms K dep × Fin n → ℝ≥0
  | (.inl x, j) => coefficient_inl K dep τ (x, j)
  | (.inr (β, false), j) => indicator_nonneg_real (G.partition_block.snd_2 β) 0 j
  | (.inr (_, true), _) => 0
def lift_to_extended_index : is_norm_on_R2 dep → extended_index_type_sieve_bilinear_intersection_axioms K dep
  | (β, false) => index_split_def K dep τ β (top K τ (G.partition_block.fst_2 β))
  | (β, true) => .inr (β, true)
def coefficient_true_branch (ω : ι → ℝ≥0) : is_norm_on_R2 dep × Fin n → ℝ≥0
  | ((β, true), j) => if ω (G.partition_block.fst_2 β) = τ (G.partition_block.fst_2 β) then indicator_nonneg_real (G.partition_block.snd_2 β) (threshold_count K τ (G.partition_block.fst_2 β)) j else 0
  | ((_, false), _) => 0
def coefficient_extended_true (ω : ι → ℝ≥0) : extended_index_type_sieve_bilinear_intersection_axioms K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => coefficient_true_branch K dep τ ω (x, j)
def recursive_sum_transform (u : ℤ) (v : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ) : extended_index_type_sieve_bilinear_intersection_axioms K dep → ℤ
  | .inl x => if (x.2 : ℕ) < top K τ (G.partition_block.fst_2 x.1) then ∑ k ∈ Finset.range (top K τ (G.partition_block.fst_2 x.1) - x.2 + 1),
      u ^ (top K τ (G.partition_block.fst_2 x.1) - x.2 - k) * v (index_split_def K dep τ x.1 k) else v (.inl x)
  | .inr x => v (.inr x)

instance : has_int_sieve_bilinear_intersection_axioms_2 (index_pair_type_sieve_bilinear_intersection_axioms K dep) := ⟨fun x => decide ((x.2 : ℕ) ≠ 0)⟩
instance : has_int_sieve_bilinear_intersection_axioms_2 (extended_index_type_sieve_bilinear_intersection_axioms K dep) := ⟨Sum.elim has_int_sieve_bilinear_intersection_axioms_2.int fun _ => true⟩
def build_index_map (z : ι → K.C → ℤ) : (extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ) → extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ :=
  reduced_valuation (fun β : partition_block dep => lift_to_extended_index K dep τ (β, false)) (fun β => .inr (β, true)) fun β => z (G.partition_block.fst_2 β)
def lift_z_with_sum_inr (y : ι → K.C → ℤ) : (extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ) → extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → ℤ :=
  reduced_valuation (fun β : partition_block dep => (Sum.inr (β, false) : extended_index_type_sieve_bilinear_intersection_axioms K dep)) (fun β => .inr (β, true)) fun β => y (G.partition_block.fst_2 β)
def lift_z_with_pair (z : ι → K.C → ℤ) : (is_norm_on_R2 dep × K.C → ℤ) → is_norm_on_R2 dep × K.C → ℤ :=
  reduced_valuation (fun β : partition_block dep => ((β, false) : is_norm_on_R2 dep)) (fun β => (β, true)) fun β => z (G.partition_block.fst_2 β)
def evaluate_z_on_dep (z : ι → K.C → ℤ) : is_norm_on_R2 dep → is_norm_on_R2 dep × K.C → A.computable_with_exp_bound := G.step_update dep (fun l => K.val (z l)) (K.row_at_label (is_norm_on_R2 dep))

structure main_structure_main_estimates_and_descent where
  I₀ : Finset pair_index_type_entropy_decomposition_determinant
  I : Finset pair_index_type_entropy_decomposition_determinant
  I' : Finset pair_index_type_entropy_decomposition_determinant
  Z : extended_index_type_sieve_bilinear_intersection_axioms K dep × K.C → integer_valued_function
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  U : ℕ → A.M.F
  h : ℕ → exists_renaming_subgroup
  disjoint_spans_preserved : Disjoint I I'
  depends_on_inl : ∀ x c, DependsOn (Z (.inl x, c)) (I : Set pair_index_type_entropy_decomposition_determinant)
  depends_on_z : ∀ x, DependsOn (Z (.inr x, ∅)) (I' : Set pair_index_type_entropy_decomposition_determinant)
  side : I₀ ⊆ I ∧ (∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set pair_index_type_entropy_decomposition_determinant)) ∧ ∀ l, is_fixed_by_group_element I₀ (h l)
  indexed_family_indep : transcendence_basis_structure Z (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep τ)) 0
  transcendence_basis_2 : transcendence_basis_structure (Z ∘ Prod.map (lift_to_extended_index K dep τ) id) (K.shifted_value (weight_function_sieve_bilinear_intersection_axioms K dep τ ∘ lift_to_extended_index K dep τ)) 0
  lie_algebra_data : K.circuit_decomposition_def (Z ∘ Prod.map Sum.inl id) (K.row_at_label (index_pair_type_sieve_bilinear_intersection_axioms K dep)) (coefficient_inl K dep τ) y₀ (K.scaled_lambda 60) 100 1
  lie_algebra_data_3 : K.circuit_decomposition_def Z (K.row_at_label _) (coefficient_zero_on_inr K dep τ) y₀ (K.scaled_lambda 60) 100 1
  det_power_times_gamma : K.cubic_dominated yp ∧ K.circuit_decomposition_def Z (K.row_at_label _) (coefficient_with_base K dep τ) yp (K.scaled_lambda 60) 100 1
  lie_algebra_data_field : ∀ ω, K.circuit_decomposition_def (Z ∘ Prod.map (lift_to_extended_index K dep τ) id) (K.row_at_label (is_norm_on_R2 dep)) (coefficient_true_branch K dep τ ω) (Θ ω) (K.scaled_lambda 60) 100 1
  lie_algebra_bound : ∀ ω, K.circuit_decomposition_def Z (K.row_at_label _) (coefficient_extended_true K dep τ ω) (Θ ω) (K.scaled_lambda 60) 100 1
  power_two_le_n : U 0 = y₀ ∧ (∀ l, U (l + 1) = U l ⊞₂ h l • U l) ∧ ∀ l ≤ K.j₀, K.good_sequence_condition_witness_weighted_valuation (K.Q ^ 43) (U l) ∧
    norm_from_origin (U l).shift_by_neg_mean ≤ √2 ^ l * kernel_induced_distance K.S (coefficient_zero_on_inr K dep τ) 0 + 2 ^ l * (2 * K.scaled_lambda 60)
variable {K dep τ}
def main_structure_main_estimates_and_descent.F (R : main_structure_main_estimates_and_descent K dep τ) : is_norm_on_R2 dep × K.C → integer_valued_function := R.Z ∘ Prod.map (lift_to_extended_index K dep τ) id
def main_structure_main_estimates_and_descent.scaled_y0 (R : main_structure_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q := (A.prime_subgroup q).scale_selection ((m : ℝ≥0) • R.y₀)
def main_structure_main_estimates_and_descent.scaled_y0_plus_theta (R : main_structure_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ) (ω : ι → ℝ≥0) : A.X q := (A.prime_subgroup q).scale_selection ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))
structure good_function_structure_probabilistic_independence_bounds (R : main_structure_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  pos : 0 < m
  lo : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.L - K.growth_rate_param
  step : ∀ (β : partition_block dep) (i : ℕ), i + 1 ≤ top K τ (G.partition_block.fst_2 β) → inductive_step_bounded_approximation_arrays (X := A.X q) R.Z ((A.prime_subgroup q).scale_selection ((m : ℝ≥0) • R.yp))
    (extend_value_with_phi (elementary_row_update (index_split_def K dep τ β (i + 1)) (index_split_def K dep τ β i) (((q : ℕ) : ℤ) ^ m))) (K.π / (K.Q : ℝ) ^ 20) (m * K.scaled_lambda 59)
  merge : ∀ l < K.j₀, A.B.mod_index q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.U l) (R.h l • R.U l) ≤ K.S.η ∧
    A.B.mod_index q (((K.Q ^ 100 : ℕ) : ℝ≥0) • R.h l • R.U l) (R.U l) ≤ K.S.η
def main_structure_main_estimates_and_descent.sieve_construction_estimates (R : main_structure_main_estimates_and_descent K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.B.mod_index q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.S.η
def main_structure_main_estimates_and_descent.step_condition (R : main_structure_main_estimates_and_descent K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  inductive_step_bounded_approximation_arrays R.Z (R.scaled_y0 q m) (extend_value_with_phi (recursive_sum_transform K dep τ (((q : ℕ) : ℤ) ^ m))) (K.π / 4) (m * (2 * (K.Q : ℝ) ^ 2 * K.lam))
end section_name_8

section Laws
variable (K : valuation_system_axioms A n) {dep : ι → ℕ} (q : Nat.Primes) (algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ) (Λ : A.X q) (F : is_norm_on_R2 dep × K.C → integer_valued_function)
def bounded_by_exponential (c : ℕ) (z : ι → K.C → ℤ) : Prop :=
  ∀ l I, |(z l I : ℝ)| ≤ c * (((q : ℕ) : ℝ) ^ algebraic_structure_data_centralizer_adjoin_approximation l * Real.exp (K.lemma_nat_inequality (algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (q : ℕ)) I))
def factorizable_with_bound (z : ι → K.C → ℤ) : Prop := ∃ y : ι → K.C → ℤ,
  (∀ l I, |(y l I : ℝ)| ≤ if I = ∅ then Real.exp (K.lemma_nat_inequality (algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (q : ℕ)) ∅) else 0) ∧
  z = fun l I => y l I * ((q : ℕ) : ℤ) ^ algebraic_structure_data_centralizer_adjoin_approximation l
def log_distance_bound : Prop := Real.log (q : ℕ) * dist Λ chain_of_boxes.o ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J
def lower_bound_on_linear_form : Prop := ∀ (y : A.M.F) (e : ℝ), K.approx_condition_D y → 0 ≤ e → K.S.algebraic_element_condition F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
  -A.dual_weighted_def q Λ y ≤ K.scaled_lambda 10 * K.J * norm_from_origin y.shift_by_neg_mean + (K.Q : ℝ) ^ 11 * K.lam * K.J * e + K.scaled_lambda 40 * K.J
def weighted_log_inequality_sieve_bilinear_intersection_axioms (canonical_lift_to_function : is_norm_on_R2 dep → ℝ) : Prop := ∀ (N : ℕ) (s t : partition_block dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
  K.circuit_decomposition_def F (K.row_at_label (is_norm_on_R2 dep)) ((N : ℝ≥0) • G.wt dep s t) y (N * K.scaled_lambda 50) 10 (K.Q ^ 10) →
  N * (K.weighted_sum_sieve_parameters_and_approximation canonical_lift_to_function (G.wt dep s t) - K.scaled_lambda 9 * K.lam * K.J) ≤ Real.log (q : ℕ) * (A.prime_subgroup q).b y Λ
def existence_of_step_with_bound : Prop := ∀ z, factorizable_with_bound K q algebraic_structure_data_centralizer_adjoin_approximation z →
  ∃ h : exists_renaming_subgroup, Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.scaled_lambda 10 * K.J ∧ twisted_all_steps_in_complement (transformed_process h F) (canonical_choice (lift_z_with_pair K dep z) F) K.π
def distance_bound_condition (ω : ι → ℝ≥0) (p : A.X q) : Prop := ∀ x : A.M.F,
  K.circuit_decomposition_def F (K.row_at_label (is_norm_on_R2 dep)) (G.wt dep 0 fun β => ω (G.partition_block.fst_2 β)) x (K.scaled_lambda 50) 10 (K.Q ^ 10) →
  Real.log (q : ℕ) * dist p Λ ≤ K.J * (norm_from_origin x.shift_by_neg_mean + K.scaled_lambda 10) ∧ ∀ v : A.M.F,
    Real.log (q : ℕ) * (A.prime_subgroup q).b v Λ + K.J * inner_product_form v.shift_by_neg_mean x.shift_by_neg_mean - K.scaled_lambda 10 * K.J * norm_from_origin v.shift_by_neg_mean ≤ Real.log (q : ℕ) * (A.prime_subgroup q).b v p
end Laws

structure main_data_bundle (K : valuation_system_axioms A n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  F : is_norm_on_R2 dep × K.C → integer_valued_function
  canonical_lift_to_function : is_norm_on_R2 dep → ℝ
  algebraic_structure_data_centralizer_adjoin_approximation : ι → ℕ
  mv : (ι → K.C → ℤ) → exists_renaming_subgroup
  le : ((q : ℕ) : ℝ) ≤ 2 * K.J ^ 10
  atom_2 : (A.prime_subgroup q).atom_2 Λ = 0
  indexed_family_indep : transcendence_basis_structure F (K.shifted_value canonical_lift_to_function) 0
  size : ∀ α, K.has_nat_size α.2 (canonical_lift_to_function α) ∧ K.growth_rate_param ≤ canonical_lift_to_function α
  interleave_sequences_transcendental_element_existence : ∀ l, τ l * K.J ≤ algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (q : ℕ) ∧ algebraic_structure_data_centralizer_adjoin_approximation l * Real.log (q : ℕ) ≤ 2 * K.J
  action_fixes_zero : mv 0 = 1
  twisted_step_bound : ∀ z, bounded_by_exponential K q algebraic_structure_data_centralizer_adjoin_approximation 2 z → twisted_all_steps_in_complement (transformed_process (mv z) F) (canonical_choice (lift_z_with_pair K dep z) F) K.π
  realized_L_lipschitz : log_distance_bound K q Λ
  top : lower_bound_on_linear_form K q Λ F
  modified_energy_functional : weighted_log_inequality_sieve_bilinear_intersection_axioms K q Λ F canonical_lift_to_function
  small : existence_of_step_with_bound K q algebraic_structure_data_centralizer_adjoin_approximation Λ F

abbrev uniform_submodule_family (K : valuation_system_axioms A n) (dep : ι → ℕ) := ∀ P : A.pair_type_of_A_F, zmod_equidistribution_main A n P (is_norm_on_R2 dep × K.C) → (A.residue_map_abbrev P).M.Sub Unit
def construct_submodule_family (K : valuation_system_axioms A n) {dep : ι → ℕ} (z : ι → K.C → ℤ) (s t : partition_block dep → ℝ≥0) (b : ℝ) : uniform_submodule_family K dep :=
  fun P E => (K.S.scaled_y0 (evaluate_z_on_dep K dep z) (G.wt dep s t) P E).step b
def submodule_invariance {K : valuation_system_axioms A n} {dep : ι → ℕ} (U : uniform_submodule_family K dep) : Prop := ∀ P ∈ K.S.W, ∀ E, uniform_random_variable (fun ω α => E α ω) →
  ∀ h : exists_renaming_subgroup, (∀ α, loc_rename h (E α) = E α) → ((A.residue_map_abbrev P).act.hom h).app Unit (U P E) = U P E

namespace main_data_bundle
variable {K : valuation_system_axioms A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : main_data_bundle K dep τ)
abbrev ext_is_good (z : ι → K.C → ℤ) : Prop := bounded_by_exponential K a.q a.algebraic_structure_data_centralizer_adjoin_approximation 1 z
def approximation_property_auxiliary_submodule_constructions (ω : ι → ℝ≥0) : Prop := ∃ p : A.X a.q, (A.prime_subgroup a.q).atom_2 p = 0 ∧ distance_bound_condition K a.q a.Λ a.F ω p ∧
  ∀ z, a.ext_is_good z → (∀ l, ω l ≠ τ l → z l = 0) → Real.log (a.q : ℕ) * dist (a.mv z • p) p ≤ K.scaled_lambda 10 * K.J
def valid_encoding_structure_conditional_midpoint_protocol (x : G.step_data_transference_main dep (ι → K.C → ℤ)) : Prop := a.ext_is_good x.y ∧ nontrivial_weight_pair x.s x.t
def evaluated_function (z : ι → K.C → ℤ) (T : A.M.Sub Unit) : ℝ := A.local_height a.q (a.mv z • a.Λ) T
def growth_bounds_and_global_properties (T : A.M.Sub Unit) (U : uniform_submodule_family K dep) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.sub_module_closure_inductive T ∧ -A.degree_2 T + 4 ≤ c * K.D₀ ∧ K.S.almost_every_def (c * K.μ) fun P =>
    ∀ E, good_polynomial_condition_approximation_framework ((P.1 : ℕ) ^ n) a.F E (90 * K.π) → valued_lattice.join_meet_val_diff (A.subgroup_map P T) (U P E) ≤ ϱ
structure auxiliary_structure_auxiliary_submodule_constructions where
  x : (partition_block dep → ℝ≥0) → (partition_block dep → ℝ≥0) → A.M.F
  tag_of : (partition_block dep → ℝ≥0) → (partition_block dep → ℝ≥0) → ℝ → ℤ
  fin : ∀ s t, A.finite_step_range_condition (x s t)
  rep : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.cubic_dominated (x s t) ∧ K.circuit_decomposition_def a.F (K.row_at_label (is_norm_on_R2 dep)) (G.wt dep s t) (x s t) (K.scaled_lambda 60) 100 1 ∧
    A.D (x s t) ≤ K.weighted_sum_sieve_parameters_and_approximation a.canonical_lift_to_function (G.wt dep s t) + K.scaled_lambda 60 * K.lam * K.J ∧ norm_from_origin (x s t).shift_by_neg_mean ≤ K.Q * K.lam ∧
    A.dual_weighted_def a.q a.Λ (x s t) ≤ 2 * K.scaled_lambda 9 * K.lam * K.J
  shift_join : ∀ s t b, b * K.sig ≤ tag_of s t b ∧ tag_of s t b ≤ b * K.sig + 2 * K.scaled_lambda 4
  kernel_trivial_on_subspace : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.scaled_lambda 4 * K.J) ≤ A.local_height a.q a.Λ ((x s t).step (tag_of s t b))
variable {a}
def auxiliary_structure_auxiliary_submodule_constructions.val (V : a.auxiliary_structure_auxiliary_submodule_constructions) (x : G.step_data_transference_main dep (ι → K.C → ℤ)) : A.M.Sub Unit :=
  A.act_on_subgroup (a.mv x.y) ((V.x x.s x.t).step (V.tag_of x.s x.t x.β))
def auxiliary_structure_auxiliary_submodule_constructions.submodule_family_from_aux (V : a.auxiliary_structure_auxiliary_submodule_constructions) (x : G.step_data_transference_main dep (ι → K.C → ℤ)) : uniform_submodule_family K dep := construct_submodule_family K x.y x.s x.t (V.tag_of x.s x.t x.β)
end main_data_bundle

end bounded_height_framework.algebraic_number_theory_minkowski.sieve_bilinear_intersection_axioms.bounded_height_number_field_structure
