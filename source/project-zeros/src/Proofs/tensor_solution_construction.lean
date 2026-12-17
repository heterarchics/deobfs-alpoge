module
public import Proofs.cone_evaluation_sieve
public import Proofs.three_point_counting_identity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.lattice_approximation_constructions

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {D : dense_data_structure W}

inductive modal_closure_inductive (G : Set W.M.F) : W.M.F → Prop
  | pt {x : W.M.F} : x ∈ G → modal_closure_inductive G x
  | box {x y : W.M.F} : modal_closure_inductive G x → modal_closure_inductive G y → modal_closure_inductive G (x ⊞₂ y)

def tensor_vanishes_outside_set {r : ℕ} (I : Set ℝ) (t : mono_data r) : Prop := ∀ i j μ, μ ∉ I → t i j μ = 0

def solution_set_definition {r : ℕ} (S : zeta_measure_structure D) (n : ℕ) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n)) (I : Set ℝ) : Set W.M.F :=
  {x | ∃ (t : mono_data r) (u : option_int_type), all_satisfy_predicate n t ∧ tensor_vanishes_outside_set I t ∧ x = cone_family_by_option_int S n t Z u}

structure tensor_parameter_structure (p n : ℕ) where
  a : ℝ≥0
  lo : ℝ
  integral_closure_level_bounds : ℕ
  b : ℕ → ℝ → ℝ≥0
  c : ℕ → ℝ → ℝ≥0
  a_pos : 0 < a
  lo_ge_two : 2 ≤ lo
  lo_lower_bound : 3 * (a : ℝ) ≤ p * lo
  valuation_le_n : integral_closure_level_bounds ≤ n
  valuation_growth_b : additive_combinatorics_sieve.decreasing_truncated_sequence_prop integral_closure_level_bounds b
  truncated_sequence_prop : additive_combinatorics_sieve.decreasing_truncated_sequence_prop integral_closure_level_bounds c
  b_le_one : ∀ j μ, b j μ ≤ 1
  h_mu_support : ∀ j μ, b j μ ≠ 0 → lo < μ ∧ μ ∈ open_interval_one_to_p p
  support_interval_cond : ∀ j μ, c j μ ≠ 0 → lo < μ ∧ μ ∈ open_interval_one_to_p p
  b_plus_c_le_c : ∀ j μ, b j μ + c (j + 1) μ ≤ c j μ

def large_mu_set (a : ℝ) : Set ℝ := {μ | 0.76 * a ≤ μ}

def correction_term_lattice_approximation_constructions (a : ℝ) (b : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) : ℝ :=
  max 0 (6 * min (a * b j μ) μ - 3 * a * b j μ - 2 * μ)

def tensor_entry_construction (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : mono_data r := fun i j =>
  (large_mu_set a).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2) + correction_term_lattice_approximation_constructions a b j μ * density_x r i).toNNReal

def exceptional_mu_set (a : ℝ) (B : Set ℝ) (e : ℕ) : Set ℝ := (B \ large_mu_set a) ∩ {μ | |a - e * μ| < μ / 3}

def defect_function (a : ℝ) (e : ℕ) (μ : ℝ) : ℝ := max 0 (μ - 3 * |a - e * μ|)

def indicator_weighted_function (r : ℕ) (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (integral_closure_level_bounds : ℕ) (B : Set ℝ) (e : ℕ) : mono_data r := fun i j =>
  (exceptional_mu_set a B e).indicator fun μ =>
    if j < integral_closure_level_bounds then (3 * a * ((c j μ : ℝ) + r / 2) + defect_function a e μ * density_x r i).toNNReal else 0

def odd_range_filter (a lo : ℝ) : Finset ℕ := (Finset.range (⌊3 * a / lo⌋₊ + 1)).filter Odd

def complement_union_sets (a lo : ℝ) (B : Set ℝ) : Set ℝ := (large_mu_set a ∪ ⋃ e ∈ odd_range_filter a lo, exceptional_mu_set a B e)ᶜ

def complement_indicator_function (r : ℕ) (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : mono_data r := fun _ j =>
  (complement_union_sets a lo B).indicator fun μ => (3 * a * ((c j μ : ℝ) + r * (b j μ : ℝ) / 2)).toNNReal

open Classical in
def measurable_set_condition_lattice_approximation_constructions {n : ℕ} (L : tensor_parameter_structure p n) (B : Set ℝ) : Prop :=
  MeasurableSet B ∧ ∀ j μ, μ ∉ large_mu_set L.a → L.b j μ = if j < L.integral_closure_level_bounds ∧ μ ∈ B then 1 else 0

def convolution_mixture (S : zeta_measure_structure D) {n : ℕ} (L : tensor_parameter_structure p n) (r : ℕ) (N : Finset (OnePoint (ZMod p)))
    (ℓ : OnePoint (ZMod p) → option_int_type) (y : OnePoint (ZMod p) → W.M.F) (Z : product_finite_type → Fin (r + 1) → ZMod (p ^ n))
    (s : option_int_type) : W.M.F :=
  fibonacci_map_zmod_p p N (fun v => cone_family_by_option_int S n (L.a • weight_function_linear r L.b L.c) Z (ℓ v) ⊞₂ y v) (s.mk_word p)

def log_bound_expression_lattice_approximation_constructions (p r n : ℕ) : ℝ := (r + 1) * r ^ 2 * n * Real.log p

end spectral_character_approximation.lattice_approximation_constructions
