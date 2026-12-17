module
public import Mathlib
public import Proofs.iterate_average_gap

@[expose] public section

noncomputable section
namespace additive_combinatorics_sieve.langlands_T_sequence_bounds

open scoped BigOperators

variable (e al build_lattice_element : ℝ) (ω : ℕ → ℝ) (n : ℕ)

def sigma_r_V : ℝ := 1 / 2 + e

def combined_subspace : ℝ := 2 * al - 1 - 2 * build_lattice_element

def min_half_one_minus_al_plus_w : ℝ := min (1 / 2) (1 - al + build_lattice_element)

def T : ℕ → ℝ
  | 0 => min (min_half_one_minus_al_plus_w al build_lattice_element) (ω 0 + 1 - sigma_r_V e)
  | i + 1 => max 0 (min (min (T i) (ω (i + 1) + 1 - sigma_r_V e)) (T i + ω i + ω (i + 1) - 2 * e))

def f_i (i : ℕ) : ℝ := if al - build_lattice_element < T e al build_lattice_element ω i then T e al build_lattice_element ω i else min (T e al build_lattice_element ω i) build_lattice_element

def delta_i (i : ℕ) : ℝ := T e al build_lattice_element ω i - f_i e al build_lattice_element ω i

def q (i : ℕ) : ℝ := f_i e al build_lattice_element ω i + ∑ l ∈ Finset.Ioo i n, (T e al build_lattice_element ω l + f_i e al build_lattice_element ω l)

def p (i : ℕ) : ℝ := q e al build_lattice_element ω n i + delta_i e al build_lattice_element ω i

def a' (i : ℕ) : ℝ := ω i + 1 + q e al build_lattice_element ω n i

def c' (i : ℕ) : ℝ := ω i + p e al build_lattice_element ω n i

def step_mean (i : ℕ) : ℝ := (a' e al build_lattice_element ω n (i + 1) + c' e al build_lattice_element ω n i) / 2

def left_endpoint : ℕ → ℝ
  | 0 => a' e al build_lattice_element ω n 0
  | i + 1 => min (a' e al build_lattice_element ω n (i + 1)) (step_mean e al build_lattice_element ω n i)

def max_of_equivariance_maps (i : ℕ) : ℝ := max (c' e al build_lattice_element ω n i) (step_mean e al build_lattice_element ω n i)

def left_gap_positive_part_langlands_T_sequence_bounds (i : ℕ) : ℝ := iterate_step_gap_bounds.scaled_error_bound_gamma (combined_subspace al build_lattice_element) e ω i

def right_gap_positive_part_langlands_T_sequence_bounds (i : ℕ) : ℝ := iterate_step_gap_bounds.error_bound_no_gamma e ω i

def combined_left_adjustment (i : ℕ) : ℝ := p e al build_lattice_element ω n i + left_gap_positive_part_langlands_T_sequence_bounds e al build_lattice_element ω i + f_i e al build_lattice_element ω i

def combined_right_adjustment (i : ℕ) : ℝ := q e al build_lattice_element ω n i + right_gap_positive_part_langlands_T_sequence_bounds e ω i - f_i e al build_lattice_element ω i

def d (i : ℕ) : ℝ := combined_left_adjustment e al build_lattice_element ω n i - combined_right_adjustment e al build_lattice_element ω n i

structure hypotheses (i₀ : ℕ) : Prop where
  chain_edge_lengths_positive : 0 < e
  linear_log_cubic_bound : e ≤ 1 / 4
  al_nonneg : 0 ≤ al
  monotone_nat_index : al ≤ 1
  pos_lattice_elem : 0 < build_lattice_element
  omega_nonneg : ∀ i, 0 ≤ ω i
  alternating_bilinear_form_antisymmetry : Antitone ω
  commuting_element_orthogonality : ∀ i, i₀ ≤ i → ω i = 0
  h_om_monotone : ∀ i, ω i ≤ ω (i + 1) + max (combined_subspace al build_lattice_element) 0
  h_threshold_8 : (i₀ : ℝ) + 1 / (2 * e) + 3 ≤ n


end additive_combinatorics_sieve.langlands_T_sequence_bounds
