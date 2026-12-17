module
public import Proofs.height_bound_composite
public import Proofs.height_lattice_approximation
public import Proofs.uniform_height_bound_lattice

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def height_bound_condition_height_and_lattice_definitions (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), bounded_integral_vectors L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (h_infinite_place : InfinitePlace K → Fin n → Fin R)
      (main_upper_bound_expression : FinitePlace K → Fin n → Fin R), pair_nonvanishing_indexed_family L T h_infinite_place main_upper_bound_expression →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), successive_minima_condition (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -lattice_volume_bound (zeta_function_structure.mk_place_matrix_data L T h_infinite_place main_upper_bound_expression) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (product_abs_norms_finite_places T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (minkowski_bound_constant K h₁ + S₀) ≤ h →
      degree_weight_finsupp (max_minors_matrix (restrict_columns x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def existence_of_height_bound_function : Prop :=
  ∀ (good_element_condition_valuation_integrality_spectral_2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ aux_param_fn : ℕ → ℕ → ℕ → ℕ), main_approximation_conjecture_height_and_lattice_definitions good_element_condition_valuation_integrality_spectral_2 → schwarz_lemma_type_I C₃ →
    schwarz_lemma_type_II aux_param_fn → determinant_map_multiplicative → determinant_bound_with_weights_height_and_lattice_definitions_2 → ultrametric_determinant_bound_height_and_lattice_definitions_2 → exterior_power_orthogonality → height_bound_condition_height_and_lattice_definitions (subspace_theorem_parameter good_element_condition_valuation_integrality_spectral_2 C₃ aux_param_fn)

def four_pow_n_times_n_n_plus_one (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def refined_height_bound_with_explicit_function : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ), generalized_approximation_property_height_and_lattice_definitions →
    schwarz_lemma_type_I C₃ → gap_principle_span C₇ → submodule_dimension_bound_height_and_lattice_definitions → orthogonal_vector_existence_height_and_lattice_definitions → denominator_clearing_height_and_lattice_definitions Cₛ → integral_scaling_bound_height_and_lattice_definitions_2 w_complexity →
    height_bound_condition_height_and_lattice_definitions G → uniform_separate_height_bound (iteration_complexity_parameter G C₃ C₇ Cₛ w_complexity) four_pow_n_times_n_n_plus_one

def sum_zero_shift_not_in_submodule_height_and_lattice_definitions_3 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    is_special_submodule (unit_vector_matrix (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ no_proper_subsum_zero x

def main_propositional_implication : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (w_complexity : ℕ → ℕ), generalized_approximation_property_height_and_lattice_definitions →
    schwarz_lemma_type_I C₃ → gap_principle_span C₇ → integral_scaling_bound_height_and_lattice_definitions_2 w_complexity → height_bound_condition_height_and_lattice_definitions G → sum_zero_shift_not_in_submodule_height_and_lattice_definitions_3 →
    uniform_height_bound_height_and_lattice_definitions_3 fun n d t => iteration_complexity_parameter G C₃ C₇ (fun _ _ _ => 0) w_complexity n (n + 1) d t

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
