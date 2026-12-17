module

public import Proofs.sieve_lattice_existence
public import Proofs.sieve_equidistribution_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.main_sieve_estimate

variable (h η β : ℝ) (r : ℕ) (k₀ : ℤ)

def scaled_product_as_nonneg_real : ℝ≥0 := Real.toNNReal (scaled_height h * total_step_count β r)

def weighted_average_matrix_entry (i l : ℕ) : grid_function_type := fun j k =>
  (((ceiling_step_count β r - l : ℕ) : ℝ≥0) * conditional_selector h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k + conditional_weight_function h η β r k₀ (sieve_construction_estimates.op_a r η k₀ i) j k) /
    (((ceiling_step_count β r - l : ℕ) : ℝ≥0) + 2 * r)

def matrix_to_function_main_approximation_existence (i l : ℕ) : ℕ → ℝ → ℝ≥0 := (weighted_average_matrix_entry h η β r k₀ i l).iterative_join h η

open Classical in
def indicator_matrix_to_function : ℕ → ℝ → ℝ≥0 :=
  grid_function_type.iterative_join (fun j k => if j < r ∧ index_in_range η k₀ k then 1 else 0) h η

def parameter_structure_modular_frame_parameters (sc : sieve_parameter_context) (h_real_value US : ℝ) (integral_fixed_point_structure Q : ℕ) : Prop :=
  (4 : ℝ) ^ ceiling_step_count β r * (ceiling_step_count β r + 1) * sc.T ^ 10 * Q ≤ integral_fixed_point_structure ∧ h_real_value ≤ Real.log integral_fixed_point_structure ∧ Real.log integral_fixed_point_structure ≤ US ∧
    2 * Real.log integral_fixed_point_structure ≤ sc.T ^ (1 / 1000 : ℝ) ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q

def zmod_product_reindex (Φ : Type) (Q : ℕ) :
    canonical_submodule_pair.Box (fun _ : integral_section_main Φ β r => Q) ≃ (Φ × Fin (r + 1) → canonical_submodule_pair.Box fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q) where
  toFun X α b := X (α, b.2)
  invFun Y x := Y x.1 ((), x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def ceiling_bound_plus_two (sc : sieve_parameter_context) : ℕ := ⌈scaled_height h * total_step_count β r * sc.G ^ 2⌉₊ + 2

def block_diagonal_matrix_house_bound_infrastructure {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {integral_fixed_point_structure : ℕ} [NeZero integral_fixed_point_structure] (Q : ℕ) [NeZero Q]
    (J : ∀ x : integral_section_main Φ β r, w.field_sieve_data sc integral_fixed_point_structure (matrix_to_function_main_approximation_existence h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)) :
    approximation_data_field_sieve_construction w (canonical_submodule_pair.Box fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q) :=
  matrix_word_data.to_multilinear_map coefficient_vector_injective (0, 1) (scaled_product_as_nonneg_real h β r) (ceiling_bound_plus_two h β r sc) fun v =>
    approximation_data_field_sieve_construction.smul ((total_step_count β r : ℝ≥0)⁻¹)
      (sieve_equidistribution.indicator_map (fun _ : Unit × Fin (ceiling_step_count β r + 1) => Q) (some (three_point_finset v)) (2 * r : ℝ≥0)
        (sieve_equidistribution.scaled_zmod_module (Q := fun _ : Unit × Fin (ceiling_step_count β r + 1) => integral_fixed_point_structure) (2 * r : ℝ≥0) fun b => J (α, b.2)))

open Classical in
def scaled_vandermonde_construction (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (n i : ℕ) (P : Nat.Primes)
    (E : product_finite_type → Unit × Fin (ceiling_step_count β r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  (((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ •
    fibonacci_map_zmod_p (P : ℕ) (Finset.univ.image fun v : Fin 3 => option_int_type.mk_word (P : ℕ) (some (three_point_finset v)))
      (sieve_equidistribution.one_point_weighted_sum_sieve_equidistribution (w := w) P n three_point_finset (fun v => some (three_point_finset v)) (scaled_product_as_nonneg_real h β r) (fun _ => (total_step_count β r : ℝ≥0)⁻¹)
        (fun _ => (2 * r : ℝ≥0)) (fun _ b => matrix_to_function_main_approximation_existence h η β r k₀ i (b.2 : ℕ)) E)
      (sieve_equidistribution.projective_point_mod_p_sieve_equidistribution (P : ℕ) (0, 1))

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence
