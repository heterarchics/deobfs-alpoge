module

public import Proofs.box_approximation_construction
public import Proofs.sieve_hypothesis_bundle
public import Proofs.tensor_solution_construction
public import Proofs.cone_approximation_estimate

@[expose] public section

open scoped NNReal

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.main_approximation_existence.sieving_existence_2

open additive_combinatorics_sieve entropy_decomposition_determinant spectral_character_approximation.main_sieve_estimate

theorem sieving_existence : ∃ c : ℕ, ∀ {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve} {sc : sieve_parameter_context} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_real_value US zc : ℝ},
    large_params_struct h η β r k₀ → main_hypothesis_bundle_main_sieve_estimate c Θ w sc h η β r Φ k₀ z lo U h_real_value US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      2 ≤ h * Real.exp (k₀ * η) ∧ 3 * scaled_height h ≤ ((P : ℕ) : ℝ) * (h * Real.exp (k₀ * η)) ∧
        (∀ μ ∈ exponential_interval_set h η k₀, μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ)) ∧ ceiling_step_count β r < (P : ℕ) ∧
        (((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n)) ≤
          zmod_equidistribution_main.sieve_decay_power sc 1 := by
  obtain ⟨c, hc⟩ := spectral_character_approximation.main_sieve_estimate.cone_approximation_and_weight_bounds.existence_of_constant_for_main_estimate_cone_approximation_and_weight_bounds
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_real_value US zc hN hR P hP
  obtain ⟨hr, ha, h2, complex_structure_sq, multi_index_state_construction, -, h_sum_bound_3⟩ := hc hN hR P hP
  have hh : 0 < h := hN.h_pos
  have hq_inv : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_rho_le_wide_d : 0 < total_step_count β r := by
    have := hN.h_r_ge_one_2
    unfold total_step_count
    omega
  have hρ : (0 : ℝ) < (total_step_count β r : ℝ) := by exact_mod_cast h_rho_le_wide_d
  have a_not_mem_w : 0 < scaled_height h := by
    unfold scaled_height
    positivity
  refine ⟨h2, ?_, ?_, hr, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 hq_inv]
  · intro μ hμ
    exact complex_structure_sq μ hμ.1 (by linarith [hμ.2, mul_le_mul_of_nonneg_left multi_index_state_construction hh.le])
  · have ht : ((scaled_product_as_nonneg_real h β r : ℝ≥0) : ℝ) = scaled_height h * total_step_count β r := by
      unfold scaled_product_as_nonneg_real
      exact Real.coe_toNNReal _ (by positivity)
    have hcoe : (((((3 : ℕ) : ℝ≥0) * scaled_product_as_nonneg_real h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (scaled_height h * total_step_count β r))⁻¹ := by
      rw [NNReal.coe_inv, NNReal.coe_mul, ht]
      push_cast
      ring
    rw [hcoe]
    have hs : 0 ≤ √(lattice_approximation_constructions.log_bound_expression_lattice_approximation_constructions (P : ℕ) (ceiling_step_count β r) sc.n) := Real.sqrt_nonneg _
    have hcard : (0 : ℝ) ≤ (Fintype.card (integral_section_main Φ β r) : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < 3 * (scaled_height h * total_step_count β r) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [mul_nonneg hcard hs]

end spectral_character_approximation.main_sieve_estimate.main_approximation_existence.sieving_existence_2
