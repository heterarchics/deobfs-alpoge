module
public import Proofs.bounded_index_compression_3
public import Proofs.log_theta_power_bounds

@[expose] public section

noncomputable section

namespace spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds

open spectral_character_approximation.main_sieve_estimate

theorem card_formula_polynomial_theta_error_bounds (Φ : Type) [Fintype Φ] (n : ℕ) :
    (Fintype.card (integral_section_main Φ (1 / 20) n) : ℝ) = Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) := by
  show (Fintype.card ((Φ × Fin (n + 1)) × Fin (ceiling_step_count (1 / 20) n + 1)) : ℝ) = _
  rw [Fintype.card_prod (Φ × Fin (n + 1)), Fintype.card_fin]; push_cast; rw [ceiling_step_count_linear_at_one_twentieth]

theorem card_bounds (Φ : Type) [Fintype Φ] [Nonempty Φ] (n h₀ : ℕ) (hh : (10 : ℝ) ^ 5 ≤ 2 ^ h₀) :
    (1 : ℝ) ≤ Fintype.card (product_with_bounded_index Φ (1 / 20) n h₀ × Fin (n + 1)) ∧
    (Fintype.card (product_with_bounded_index Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) ≤
      Fintype.card (Φ × Fin (n + 1)) * (1200 * n + 1) * 2 ^ h₀ ∧
    (Fintype.card (Φ × Fin (n + 1)) : ℝ) * (1200 * n + 1) * 2 ^ h₀ ≤
      640000 * Fintype.card (product_with_bounded_index Φ (1 / 20) n h₀ × Fin (n + 1)) := by
  haveI := nonempty_bounded_index_compression (r := n) hh
  haveI : Nonempty (product_with_bounded_index Φ (1 / 20) n h₀) := inferInstanceAs (Nonempty (Φ × _))
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hΦ : (0 : ℝ) ≤ Fintype.card Φ := Nat.cast_nonneg _
  have e1 : Fintype.card (product_with_bounded_index Φ (1 / 20) n h₀) = Fintype.card Φ * Fintype.card (bounded_index_subtype (1 / 20) n h₀) :=
    Fintype.card_prod Φ (bounded_index_subtype (1 / 20) n h₀)
  have eL : (Fintype.card (product_with_bounded_index Φ (1 / 20) n h₀ × Fin (n + 1)) : ℝ) =
      Fintype.card Φ * Fintype.card (bounded_index_subtype (1 / 20) n h₀) * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, e1]; push_cast; ring
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : (Fintype.card (Φ × Fin (n + 1)) : ℝ) = Fintype.card Φ * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  refine ⟨by exact_mod_cast Fintype.card_pos, ?_, ?_⟩
  · have h1 := card_bound_bounded_index_compression Φ (1 / 20) n h₀
    rw [e1] at h1
    have h2 : (Fintype.card Φ * Fintype.card (bounded_index_subtype (1 / 20) n h₀) : ℝ) ≤
        Fintype.card Φ * ((ceiling_step_count (1 / 20) n + 1) * 2 ^ h₀) := by exact_mod_cast h1
    rw [ceiling_step_count_linear_at_one_twentieth] at h2
    rw [eL, derivation_mul_valuation_bound_valuation_quadratic_form_bounds]
    linarith only [mul_le_mul_of_nonneg_right h2 (by linarith only [quadratic_form_real_part_nonnegativity] : (0 : ℝ) ≤ n + 1)]
  · have h1 := card_lower_bound (r := n) hh
    push_cast at h1; rw [ceiling_step_count_linear_at_one_twentieth] at h1
    rw [eL, derivation_mul_valuation_bound_valuation_quadratic_form_bounds]
    linarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hΦ (by linarith only [quadratic_form_real_part_nonnegativity] : (0 : ℝ) ≤ n + 1))]

end spectral_character_approximation.main_sieve_estimate.bounded_index_compression.polynomial_theta_error_bounds
