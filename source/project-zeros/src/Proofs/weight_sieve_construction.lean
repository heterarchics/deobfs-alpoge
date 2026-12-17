module

public import Proofs.weight_profile_sieve
public import Proofs.zmod_lift_equidistribution
public import Proofs.filter_construction_orthogonality
public import Proofs.zmod_equidistribution_projection

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.sieve_construction_estimates

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.matrix_word_data spectral_character_approximation.canonical_submodule_pair spectral_character_approximation.Filter spectral_character_approximation.sieve_equidistribution

open Classical

def piecewise_linear_weight_sieve_construction_estimates (r : ℕ) (g : ℤ → ℕ) (l : ℕ) : grid_function_type := fun j k =>
  if j < g k then ((5 * r + (r - (l + j)) - (l + j + 1 - g k) : ℕ) : ℝ≥0) / (10 * r : ℝ≥0) else 0

def exponential_decay_weight (r : ℕ) (η : ℝ) (k₀ : ℤ) (i : ℕ) : grid_function_type := fun j k =>
  if 0 ≤ k ∧ k < ⌈Real.log 2 / η⌉ then ((r - (i + j) : ℕ) : ℝ≥0) / (5 * r : ℝ≥0)
  else if k₀ ≤ k ∧ k < 0 then (if j < r then 1 else 0) else 0

variable (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve)

def exponential_growth_condition {σ₀ : Type} (η : ℝ) (m : ℕ) (g : σ₀ → ℤ → ℕ) : Prop :=
  (∀ α k, g α k ≤ m) ∧ ∀ α k, g α k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47

structure approximation_data_structure_sieve_construction_estimates (sc : sieve_parameter_context) (h η : ℝ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀] (g : σ₀ → ℤ → ℕ)
    (q : ℕ) [NeZero q] (D R o ε lo U δ : ℝ) where
  st : approximation_data_admissible_function_sieve w sc h η (fun α => grid_function_type.exists_J_prime_halved (g α)) (fun _ : σ₀ => q) D R o ε
  abv : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (grid_function_type.exists_J_prime_halved (g α)).iterative_join h η) st.y lo U δ

variable {w}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def swap_product_indices_equiv (σ : Type) (r q : ℕ) :
    (∀ _ : σ × Fin (r + 1), ZMod q) ≃ (∀ _ : Fin (r + 1), ∀ _ : σ, ZMod q) where
  toFun X l a := X (a, l)
  invFun Y α := Y α.2 α.1
  left_inv _ := rfl
  right_inv _ := rfl

def lift_box_element (r : ℕ) {q : ℕ} [NeZero q] (y : approximation_data_field_sieve_construction w (Box fun _ : σ => q)) :
    approximation_data_field_sieve_construction w (Box fun _ : σ × Fin (r + 1) => q) :=
  preimage_2 (swap_product_indices_equiv σ r q) (matrix_word_data.equiv_is_valid _)
    (approximation_data_field_sieve_construction.iInf_mem_x fun l : Fin (r + 1) => approximation_data_field_sieve_construction.smul ((r - (l : ℕ) : ℕ) : ℝ≥0) y)

def lift_and_scale_box_element (r : ℕ) {q : ℕ} [NeZero q] (y : approximation_data_field_sieve_construction w (Box fun _ : σ => q)) (q' : ℕ) [NeZero q'] (ϖ : ℝ≥0)
    (R : ℕ) : approximation_data_field_sieve_construction w (Box fun _ : σ × Fin (r + 1) => q') :=
  approximation_data_field_sieve_construction.smul (10 * r : ℝ≥0)⁻¹ (scaled_combination_filter ϖ R fun v => indicator_map (fun _ : σ × Fin (r + 1) => q') v 0 (lift_box_element r y))

def subtract_threshold_sieve_construction_estimates (a : grid_function_type) (θ : ℝ≥0) : grid_function_type := fun j k => a j k - θ

def cap_at_threshold (a : grid_function_type) (θ : ℝ≥0) : grid_function_type := fun j k => min (a j k) θ

def scalar_multiply_weight (c : ℝ≥0) (a : grid_function_type) : grid_function_type := fun j k => c * a j k

variable (w)

structure solution_data_structure_sieve_construction_estimates (sc : sieve_parameter_context) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₁ : ℕ) [NeZero q] [NeZero q₁]
    (a b : σ → grid_function_type) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ cost_structure h_cost em : ℝ) where
  y : approximation_data_field_sieve_construction w (Box fun _ : σ => q)
  rat : shift_invariance_bounds y R D o
  ball_bounds : y_common_value y ≤ ν
  Z_satisfies_relation : ∃ ζ : ∀ α, structure_with_cell_distance_bound w sc q ((a α).iterative_join h η), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) ∧
    corner_distance_structure y (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (e * Real.sqrt (Fintype.card σ))
  abv : zmod_equidistribution_main.lwe_rounding_error_bound sc (fun α => (a α).iterative_join h η) y lo U δ
  upper : ∀ ζ₁ : ∀ α, structure_with_cell_distance_bound w sc q₁ ((b α).iterative_join h η), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ₁ α)) →
    Le zmod_shift_add y (matrix_word_data.add (approximation_data_field_sieve_construction.scaled_cycle θ) (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ₁ α).toapproximation_data_field_sieve_construction)))
      (δ₁ * Real.sqrt (Fintype.card σ))
  mod : valuation_ordering_property y cost_structure h_cost em

structure threshold_conditions (c : ℕ) (Θ : ℝ) (sc : sieve_parameter_context) (h η : ℝ) (M : ℕ) : Prop where
  ge : 100 ≤ Θ
  pow_le : Θ ^ c ≤ sc.T
  names : (M : ℝ) ≤ Θ
  eta : η⁻¹ ≤ Θ
  param_b_n_k_product : sc.n * Real.log sc.Y ≤ Θ
  hT : Real.log (h * sc.T) ≤ Θ
  coeff_at_shifted_index : 0 < η
  eta_le_s_neg_three : η ≤ 1 / 10000
  h_threshold_8 : 2 ≤ sc.n

def box_pair_second_component_update {σ : Type} {q q₂ q₃ : ℕ} (p : (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) (d : Box fun _ : σ => q₃) :
    (Box fun _ : σ => q) × (Box fun _ : σ => q₂) :=
  (p.1, zmod_shift_add p.2 d)

structure filtering_conditions (sc : sieve_parameter_context) (h η : ℝ) (σ : Type) [Fintype σ] [DecidableEq σ] (q q₂ q₃ : ℕ) [NeZero q]
    [NeZero q₂] [NeZero q₃] (a b : σ → grid_function_type) (θ c : ℝ≥0) (D R o ν e lo U δ δ₁ cost_structure h_cost em : ℝ) where
  y : approximation_data_field_sieve_construction w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))
  rat : shift_invariance_bounds y R D o
  ball_bounds : y_common_value y ≤ ν
  Z_satisfies_relation : ∃ (h_cell_distance_bound_2 : ∀ α, structure_with_cell_distance_bound w sc q ((cap_at_threshold (a α) θ).iterative_join h η))
      (h_shifted_approx_struct : ∀ α, structure_with_cell_distance_bound w sc q₂ ((subtract_threshold_sieve_construction_estimates (a α) θ).iterative_join h η)),
    (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_cell_distance_bound_2 α)) ∧ (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (h_shifted_approx_struct α)) ∧
    corner_distance_structure y (approximation_data_field_sieve_construction.box (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_cell_distance_bound_2 α).toapproximation_data_field_sieve_construction) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (h_shifted_approx_struct α).toapproximation_data_field_sieve_construction))
      (e * Real.sqrt (Fintype.card σ))
  abv : zmod_equidistribution_main.lwe_rounding_error_bound sc (Sum.elim (fun α => (cap_at_threshold (a α) θ).iterative_join h η) fun α => (subtract_threshold_sieve_construction_estimates (a α) θ).iterative_join h η)
    (preimage_2 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
      (probabilistic_independence_bounds.equiv_is_valid _) y) lo U δ
  upper : ∀ ζ : ∀ α, structure_with_cell_distance_bound w sc q₃ ((b α).iterative_join h η), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
    Le box_pair_second_component_update y (approximation_data_field_sieve_construction.smul c (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction)) (δ₁ * Real.sqrt (Fintype.card σ))
  mod : valuation_ordering_property y cost_structure h_cost em

end spectral_character_approximation.sieve_construction_estimates
