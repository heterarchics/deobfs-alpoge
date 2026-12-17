module
public import Mathlib
public import Proofs.iterate_average_gap

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.langlands_T_sequence_bounds

open scoped BigOperators

variable (e al real_to_complex : ℝ) (ω : ℕ → ℝ) (n : ℕ)

def coefficient_true_branch : ℝ := 1 / 2 + e

def indicator_nnreal_module_map_teichmuller : ℝ := 2 * al - 1 - 2 * real_to_complex

def min_half_one_minus_al_plus_w : ℝ := min (1 / 2) (1 - al + real_to_complex)

def T : ℕ → ℝ
  | 0 => min (min_half_one_minus_al_plus_w al real_to_complex) (ω 0 + 1 - coefficient_true_branch e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - coefficient_true_branch e)) (T i + ω i + ω (i + 1) - 2 * e))

def entropy_bound_function (i : ℕ) : ℝ := if al - real_to_complex < T e al real_to_complex ω i then T e al real_to_complex ω i else min (T e al real_to_complex ω i) real_to_complex

def delta_i (i : ℕ) : ℝ := T e al real_to_complex ω i - entropy_bound_function e al real_to_complex ω i

def q (i : ℕ) : ℝ := entropy_bound_function e al real_to_complex ω i + ∑ l ∈ Finset.Ioo i n, (T e al real_to_complex ω l + entropy_bound_function e al real_to_complex ω l)

def p (i : ℕ) : ℝ := q e al real_to_complex ω n i + delta_i e al real_to_complex ω i

def a' (i : ℕ) : ℝ := ω i + 1 + q e al real_to_complex ω n i

def c' (i : ℕ) : ℝ := ω i + p e al real_to_complex ω n i

def step_mean (i : ℕ) : ℝ := (a' e al real_to_complex ω n (i + 1) + c' e al real_to_complex ω n i) / 2

def left_endpoint : ℕ → ℝ
  | 0 => a' e al real_to_complex ω n 0
  | i + 1 => min (a' e al real_to_complex ω n (i + 1)) (step_mean e al real_to_complex ω n i)

def max_of_equivariance_maps (i : ℕ) : ℝ := max (c' e al real_to_complex ω n i) (step_mean e al real_to_complex ω n i)

def left_gap_positive_part_langlands_T_sequence_bounds (i : ℕ) : ℝ := iterate_step_gap_bounds.scaled_error_bound_gamma (indicator_nnreal_module_map_teichmuller al real_to_complex) e ω i

def right_gap_positive_part_langlands_T_sequence_bounds (i : ℕ) : ℝ := iterate_step_gap_bounds.error_bound_no_gamma e ω i

def combined_left_adjustment (i : ℕ) : ℝ := p e al real_to_complex ω n i + left_gap_positive_part_langlands_T_sequence_bounds e al real_to_complex ω i + entropy_bound_function e al real_to_complex ω i

def combined_right_adjustment (i : ℕ) : ℝ := q e al real_to_complex ω n i + right_gap_positive_part_langlands_T_sequence_bounds e ω i - entropy_bound_function e al real_to_complex ω i

def d (i : ℕ) : ℝ := combined_left_adjustment e al real_to_complex ω n i - combined_right_adjustment e al real_to_complex ω n i

structure lie_submodule_congruence_data (i₀ : ℕ) : Prop where
  chain_edge_lengths_positive : 0 < e
  degree_bound_under_map_over_morphism : e ≤ 1 / 4
  al_nonneg : 0 ≤ al
  monotone_nat_index : al ≤ 1
  pos_lattice_elem : 0 < real_to_complex
  omega_nonneg : ∀ i, 0 ≤ ω i
  alternating_bilinear_form_antisymmetry : Antitone ω
  commuting_element_orthogonality : ∀ i, i₀ ≤ i → ω i = 0
  h_om_monotone : ∀ i, ω i ≤ ω (i + 1) + max (indicator_nnreal_module_map_teichmuller al real_to_complex) 0
  h_threshold_2 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n


end additive_combinatorics_sieve.langlands_T_sequence_bounds
