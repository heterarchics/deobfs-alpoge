module
public import Proofs.weight_profile_sieve
public import Proofs.zmod_lift_equidistribution
public import Proofs.predicate_height_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds

open Classical

section large_parameter_constraints

def ceiling_step_count (β : ℝ) (r : ℕ) : ℕ := ⌈60 * (r : ℝ) / β⌉₊

def total_step_count (β : ℝ) (r : ℕ) : ℕ := ceiling_step_count β r + 2 * r

def fractional_weight (β : ℝ) (r : ℕ) : ℝ := (2 - β / 2) * ceiling_step_count β r / (3 * total_step_count β r)

def scaled_height (h : ℝ) : ℝ := 7 / 5 * h

def exponential_scale (h η : ℝ) (k : ℤ) : ℝ := h * Real.exp ((k + 1) * η)

def exponential_in_beta_band (h η β : ℝ) (k : ℤ) : Prop :=
  scaled_height h * (1 - β) ≤ h * Real.exp (k * η) ∧ exponential_scale h η k ≤ scaled_height h * (1 + β)

def log_two_over_eta_ceil (η : ℝ) : ℤ := ⌈Real.log 2 / η⌉

def index_in_range (η : ℝ) (k₀ k : ℤ) : Prop := k₀ ≤ k ∧ k < log_two_over_eta_ceil η

def exponential_interval_set (h η : ℝ) (k₀ : ℤ) : Set ℝ :=
  {μ | h * Real.exp (k₀ * η) < μ ∧ μ ≤ h * Real.exp (log_two_over_eta_ceil η * η)}

end large_parameter_constraints

section data_structure_indexed_norm_entropy_fiber

variable (h η β : ℝ) (r : ℕ)

def calculate_ratio_term (b c : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  (3 * scaled_height h * (c + ceiling_step_count β r * b / 2) +
      max 0 (6 * min (scaled_height h * b) μ - 3 * scaled_height h * b - 2 * μ) * ((ceiling_step_count β r : ℝ) / 2 - l)) /
    (3 * scaled_height h * total_step_count β r)

def map_to_nnreal (b c : grid_function_type) (l : ℕ) : grid_function_type := fun j k =>
  Real.toNNReal (calculate_ratio_term h β r (b j k) (c j k) l (exponential_scale h η k))

def scaled_map_function (ω : grid_function_type) (l : ℕ) : grid_function_type := map_to_nnreal h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l

variable (k₀ : ℤ)

def conditional_selector (ω : grid_function_type) : grid_function_type := fun j k =>
  if exponential_in_beta_band h η β k then ω j k else if index_in_range η k₀ k then (if j < r then 1 else 0) else 0

def conditional_weight_function (ω : grid_function_type) : grid_function_type := fun j k =>
  if exponential_in_beta_band h η β k then (r : ℝ≥0) * ω j k
  else if index_in_range η k₀ k then (if j < r then ((2 * r - j : ℕ) : ℝ≥0) else 0) else 0

def main_approximation_existence (ω : grid_function_type) (l : ℕ) : grid_function_type := fun j k =>
  (((ceiling_step_count β r - l : ℕ) : ℝ≥0) * conditional_selector h η β r k₀ ω j k + conditional_weight_function h η β r k₀ ω j k) / (total_step_count β r : ℝ≥0)

def conditional_transform (ω : grid_function_type) (l : ℕ) : grid_function_type := fun j k =>
  if exponential_in_beta_band h η β k then map_to_nnreal h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k
  else if index_in_range η k₀ k then
    (if j < r then Real.toNNReal ((2 - 4 / 5 * β) * ceiling_step_count β r / (3 * total_step_count β r)) else 0)
  else 0

def exponential_nilpotent (l : ℕ) : grid_function_type := fun ν k =>
  if exponential_in_beta_band h η β k then
    Real.toNNReal (calculate_ratio_term h β r (max 0 (1 - (ν : ℝ) / r)) (r * max 0 (1 - (ν : ℝ) / r)) l (exponential_scale h η k) -
      fractional_weight β r)
  else 0

end data_structure_indexed_norm_entropy_fiber

section permutation_encoding_structure

variable (Φ : Type) (β : ℝ) (r : ℕ)

abbrev integral_section_main : Type := (Φ × Fin (r + 1)) × Fin (ceiling_step_count β r + 1)

variable {Φ β r} (h η : ℝ) (k₀ : ℤ)

def apply_scaled_map (local_embedding : Φ × Fin (r + 1) → grid_function_type) : integral_section_main Φ β r → grid_function_type := fun x =>
  scaled_map_function h η β r (local_embedding x.1) x.2

def compute_scaled_config : integral_section_main Φ β r → grid_function_type := fun x => conditional_transform h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) x.2

def compute_weighted_sum : integral_section_main Φ β r → grid_function_type := fun x => main_approximation_existence h η β r k₀ (sieve_construction_estimates.op_a r η k₀ x.1.2) x.2

def compute_shifted_sequence : integral_section_main Φ β r → grid_function_type := fun x j k => exponential_nilpotent h η β r x.2 (x.1.2 + j) k

end permutation_encoding_structure

section Map

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

def normalized_level_factor (β : ℝ) (r : ℕ) (l : Fin (ceiling_step_count β r + 1)) : ℝ≥0 :=
  ((ceiling_step_count β r - l + r : ℕ) : ℝ≥0) / (total_step_count β r : ℝ≥0)

def box_index_equiv (q : ℕ) :
    canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => q) ≃ (Fin (ceiling_step_count β r + 1) → canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q) where
  toFun X l α := X (α, l)
  invFun Y x := Y x.2 x.1
  left_inv X := rfl
  right_inv Y := rfl

def lift_scaled_box {q : ℕ} [NeZero q] (y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Φ × Fin (r + 1) => q)) :
    approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q) :=
  matrix_word_data.preimage_2 (box_index_equiv q) (matrix_word_data.equiv_is_valid _) (approximation_data_field_sieve_construction.iInf_mem_x fun l => approximation_data_field_sieve_construction.smul (normalized_level_factor β r l) y)

def half_sum_def {q : ℕ} [NeZero q] (v : option_int_type) (q' : ℕ) [NeZero q'] (Y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q)) :
    approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q') :=
  approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹)
    (sieve_equidistribution.indicator_map (fun _ : integral_section_main Φ β r => q') v (2 * r : ℝ≥0) (approximation_data_field_sieve_construction.smul (total_step_count β r : ℝ≥0) Y))

def three_point_finset : Fin 3 → ℤ := ![1, 2, -1]

theorem coefficient_vector_injective : Function.Injective three_point_finset := by
  unfold Function.Injective three_point_finset
  decide

def combine_box_elements (h : ℝ) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q'] (R₀ : ℕ)
    (Y : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q)) : approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : integral_section_main Φ β r => q') :=
  matrix_word_data.to_multilinear_map coefficient_vector_injective (0, 1) (Real.toNNReal (scaled_height h * total_step_count β r)) R₀ fun i =>
    half_sum_def (some (three_point_finset i)) q' Y

end Map

section Hyp

structure large_params_struct (h η β : ℝ) (r : ℕ) (k₀ : ℤ) : Prop where
  h_pos : 0 < h
  beta_pos_x : 0 < β
  beta_bound_4 : β ≤ 1 / 20
  h_eta_pos_4 : 0 < η
  eta_bound_7 : η ≤ β / 100
  h_r_ge_one_2 : 1 ≤ r
  k_nonpositive : k₀ ≤ 0

end Hyp

end spectral_character_approximation.main_sieve_estimate
