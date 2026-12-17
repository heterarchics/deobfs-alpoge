module

public import Proofs.crt_zmod_combination
public import Proofs.modular_decomposition_existence
public import Proofs.power_map_sieve_currying
public import Proofs.taylor_shift_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_approximation_existence_crt_approximation_existence {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {S G : ℝ} (hreg : w.ultrafilter_growth_data ω S G) {n r : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (A : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0)
    (hA : bounded_coefficient_condition_additive_combinatorics_sieve ω S n fun _ (ν : κ × Fin (r + 1) × w.D) => A ν.1 ν.2.1)
    (hcard : (Fintype.card ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    {q₂ q₃ m : ℕ} [NeZero q₂] [NeZero q₃] [NeZero m] (hq3_2 : q₃ = q₂ * m) (h_det_norm_lower_bound : valuation_and_integral_element_tools ω S n q₂)
    (hm : (4 : ℝ) ^ r * S ^ 30 ≤ m) (h_parameter_size_constraints : parameter_size_constraints_complexity_degree_bounds ω S n fun _ : κ × Fin (r + 1) × w.D => q₃)
    (v : ℤ) (boolean_component_weight : 1 ≤ v ∧ v ≤ 3) (Z : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D q₂)
    (U : κ × Fin (r + 1) → product_finite_type → vec_mod_q w.D m) (hZU : uniform_random_variable (shifted_pair (fun o ν => Z ν o) fun o ν => U ν o))
    (matrix_block_diagonal_support : partition_block) (hb_cast_k : matrix_block_diagonal_support.Is fun o ν => U ν o) (hoff : matrix_block_diagonal_support.is_compatible_with fun o ν => Z ν o) (ϱ : ℝ≥0)
    (h_coe_to_nnreal_le : (ϱ : ℝ) ≤ S) (h_kernel_cond : ∀ P ∈ ω.S, ∀ (ν : κ × Fin (r + 1) × w.D) μ, A ν.1 ν.2.1 0 μ ≤ ϱ) {P : Nat.Primes} (hP : P ∈ ω.S) :
    ∃ E' : κ × Fin (r + 1) × w.D → product_finite_type → ZMod ((P : ℕ) ^ n),
      additive_combinatorics_sieve.valid_modular_assignment (delta_i S) E' (fun ν => entropy_decomposition_determinant.probabilistic_independence_bounds.lift_vec_to_O (combine_zmod_values_via_crt w q₂ m q₃ v Z U ν)) ∧
      ∀ E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
        w.evasion_condition_field_sieve_construction_2 P n (delta_i S) E (fun ν => w.twisted_module_map 1 (Z ν)) →
        dist (spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.single_step (w.A.res P) matrix_block_diagonal_support ϱ (w.omega_is_good.cone_module_from_family P n (fun ν => A ν.1 ν.2.1) E'))
          (construct_modular_element w P n A (fun _ => ((v : ℤ) : ZMod ((P : ℕ) ^ n))) E) ≤ 1 / (2 * S) := by
  classical
  obtain ⟨hSt, h_card_bound_24, h_remaining_assumption⟩ := hA
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  obtain ⟨F₀, Q, ψ, affine_theta_formula, hX, hH⟩ := valid_modular_assignment.modular_decomposition_existence_modular_decomposition hreg hq3_2 h_det_norm_lower_bound hm h_parameter_size_constraints v boolean_component_weight Z U hZU hP
  refine ⟨_, hH, fun E hE => ?_⟩
  have h1 := sieve_currying_reduction.sieve_error_bound_sieve_currying_reduction hreg hq3_2 h_card_bound_24 h_det_norm_lower_bound h_parameter_size_constraints v Z U hZU matrix_block_diagonal_support hb_cast_k hoff hP F₀ Q affine_theta_formula hX A
    (hSt P hP).1 ϱ h_coe_to_nnreal_le (h_kernel_cond P hP) ψ
  have h2 := grid_function_type.approximation_distance_bound_taylor_shift_galois_bound hreg hcard h_det_norm_lower_bound hP (h_remaining_assumption P hP) Z F₀ Q U affine_theta_formula hX v A (hSt P hP).1 ϱ h_coe_to_nnreal_le
    (h_kernel_cond P hP) E hE
  have hS0 : (0 : ℝ) < S := by linarith
  have bounded_height_and_index_main_implication : S ^ (-5 : ℝ) = (S ^ 5)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have dot_product_expand : S ^ (-13 : ℝ) = (S ^ 13)⁻¹ := by rw [Real.rpow_neg hS0.le]; norm_cast
  have h4 : (14 : ℝ) ≤ S ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 4]
  have inverse_power_le : (S ^ 13)⁻¹ ≤ (S ^ 5)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hfin : 7 * (S ^ 5)⁻¹ ≤ 1 / (2 * S) := by
    rw [show S ^ 5 = S * S ^ 4 by ring, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hS0.le]
  refine le_trans (dist_triangle _ _ _) (le_trans (add_le_add h1 h2) ?_)
  rw [bounded_height_and_index_main_implication, dot_product_expand]
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.crt_approximation_existence
