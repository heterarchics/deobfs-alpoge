module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form

theorem main_complex_inequality_2 {supported_by_K_only R B B₁ κ : ℝ} (hc : 100 ≤ supported_by_K_only) (hR : 1 ≤ R) (hB : 0 ≤ B) (hB₁ : 0 ≤ B₁) (hκ : 0 < κ)
    (h_kappa_ge_one : κ ≤ 1) :
    supported_by_K_only + supported_by_K_only * (2 * supported_by_K_only * R + 4) * Real.log (2 * (2 * supported_by_K_only * R + 4) / (κ / (10 * (B + B₁ + 3)))) ^ 2 +
        2 * (supported_by_K_only * (4 * supported_by_K_only * R + 10) * Real.log (2 * (4 * supported_by_K_only * R + 10) / (κ / (10 * (B + B₁ + 3))))) +
        2 * (supported_by_K_only * R * Real.log (2 * R / (κ / (10 * (B + B₁ + 3))))) ≤
      100 * supported_by_K_only ^ 3 * R * Real.log (100 * supported_by_K_only * R * (B + B₁ + 3) / κ) ^ 2 := by
  have hc0 : 0 < supported_by_K_only := by linarith
  have r_nonneg : 0 < R := by linarith
  have hcR : 100 ≤ supported_by_K_only * R := by nlinarith
  have hrw : ∀ a : ℝ, 2 * a / (κ / (10 * (B + B₁ + 3))) = 20 * a * (B + B₁ + 3) / κ := by
    intro a
    rw [div_div_eq_mul_div]
    ring
  rw [hrw (2 * supported_by_K_only * R + 4), hrw (4 * supported_by_K_only * R + 10), hrw R]
  set D := B + B₁ + 3 with hD
  have valuation_descend : 3 ≤ D := by linarith
  set X := 100 * supported_by_K_only * R * D / κ with hX
  have hbound : ∀ a : ℝ, 1 ≤ a → 20 * a ≤ 100 * supported_by_K_only * R →
      0 ≤ Real.log (20 * a * D / κ) ∧ Real.log (20 * a * D / κ) ≤ Real.log X := by
    intro a imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer
    have h1 : 1 ≤ 20 * a * D / κ := by
      rw [le_div_iff₀ hκ]
      nlinarith
    have h2 : 20 * a * D / κ ≤ X := by
      rw [hX]
      apply div_le_div_of_nonneg_right _ hκ.le
      nlinarith
    exact ⟨Real.log_nonneg h1, Real.log_le_log (by linarith) h2⟩
  have h_x_cubed_le : 3 ≤ X := by
    rw [hX, le_div_iff₀ hκ]
    nlinarith
  have complexification_tensor_lift : 1 ≤ Real.log X := by
    have he := Real.exp_one_lt_three
    have hle : Real.exp 1 ≤ X := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos 1) hle
  obtain ⟨h_bound_witness, l1⟩ := hbound (2 * supported_by_K_only * R + 4) (by nlinarith) (by nlinarith)
  obtain ⟨h_bound_result_2, choice_q_H_pi_bound⟩ := hbound (4 * supported_by_K_only * R + 10) (by nlinarith) (by nlinarith)
  obtain ⟨pi_plus_terms_bound, choice_H_pi_plus_terms_le_2T⟩ := hbound R hR (by nlinarith)
  set L := Real.log X
  set a1 := Real.log (20 * (2 * supported_by_K_only * R + 4) * D / κ)
  set a2 := Real.log (20 * (4 * supported_by_K_only * R + 10) * D / κ)
  set a3 := Real.log (20 * R * D / κ)
  have h_reg_cond : L ≤ L ^ 2 := by nlinarith
  have s1 : a1 ^ 2 ≤ L ^ 2 := by nlinarith
  have t0 : supported_by_K_only ≤ supported_by_K_only * L ^ 2 := by nlinarith
  have t1 : supported_by_K_only * (2 * supported_by_K_only * R + 4) * a1 ^ 2 ≤ supported_by_K_only * (2 * supported_by_K_only * R + 4) * L ^ 2 :=
    mul_le_mul_of_nonneg_left s1 (mul_nonneg hc0.le (by linarith))
  have t2 : supported_by_K_only * (4 * supported_by_K_only * R + 10) * a2 ≤ supported_by_K_only * (4 * supported_by_K_only * R + 10) * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0.le (by linarith))
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : supported_by_K_only * R * a3 ≤ supported_by_K_only * R * L ^ 2 :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcc : 100 * (supported_by_K_only * R) ≤ supported_by_K_only * (supported_by_K_only * R) := mul_le_mul_of_nonneg_right hc (by linarith)
  have symplectic_action_implies_matrix_en : supported_by_K_only * L ^ 2 * (10 * supported_by_K_only * R + 2 * R + 25) ≤ supported_by_K_only * L ^ 2 * (100 * supported_by_K_only ^ 2 * R) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc0.le (sq_nonneg L))
  nlinarith [t0, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en]

theorem linear_bound_in_parameters_entropy_energy_bounds {supported_by_K_only E κ δ : ℝ} (hc : 100 ≤ supported_by_K_only) (hE : 0 ≤ E) (hκ : 0 < κ) (hδ : 0 ≤ δ) (height_discriminant : 30 * δ ≤ κ) :
    2 * (2 * κ + 2 * δ) + ((supported_by_K_only + 1) * E + 3 * δ) + (supported_by_K_only * E + 3 * δ) + 2 * ((supported_by_K_only + 1) * κ + 3 * δ) ≤
      10 * supported_by_K_only * (E + κ) := by
  nlinarith [mul_le_mul_of_nonneg_right hc hE, mul_le_mul_of_nonneg_right hc hκ.le]

end additive_combinatorics_sieve.Field.field_galois_approximation.partial_rref_form
