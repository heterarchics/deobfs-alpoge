module

public import Proofs.limit_stabilization_convergence
public import Proofs.gl2_poly_transform
import Proofs.even_floor_weight_limit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

section R
variable {p : ℕ} [Fact p.Prime]
theorem evaluation_at_six_is_six_or_two (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]} (h : IsCoprime f g)
    (hpos : 0 < global_weighted_sum (fun _ => a) (small_primes_finset p) f g) :
    reduce_modulo_place f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨ reduce_modulo_place f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  frobenius_polynomial_weights.value_at_six_is_two_or_six hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem formula_for_large_card (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (limit_delta_constant_weight N ω : ℝ) = N.card * ω - 2 ∧ (0 < limit_delta_constant_weight N ω → frobenius_endomorphism_exists N ω = id) := by
  have hd := frobenius_polynomial_weights.weight_formula_large_card N ω h₁ h₂
  refine ⟨hd, fun h => (frobenius_polynomial_weights.exact_value_when_positive N ω ?_).2⟩
  have h₂' : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith), ← hd]
  exact h
theorem formula_for_card_three (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (limit_delta_constant_weight N ω : ℝ) = 4 - 3 * ω ∧ (0 < limit_delta_constant_weight N ω → frobenius_endomorphism_exists N ω = id) := by
  have hd := frobenius_polynomial_weights.weight_formula_card3 N ω h3 h₁ h₂
  refine ⟨hd, fun h => (frobenius_polynomial_weights.exact_value_when_positive N ω ?_).2⟩
  have h₁' : (1 : ℝ) ≤ ω := h₁
  have h' : (0 : ℝ) < limit_delta_constant_weight N ω := h
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith
theorem five_times_le_three_omega (h3 : N.card = 3) (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * limit_delta_constant_weight N ω ≤ 3 * ω := by
  have := frobenius_polynomial_weights.weight_upper_bound_card3 N ω h3 h
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith
theorem at_six_is_six_or_two (hp : 7 ≤ p) (h : 0 < limit_delta_constant_weight (small_primes_finset p) ω) :
    frobenius_endomorphism_exists (small_primes_finset p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      frobenius_endomorphism_exists (small_primes_finset p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hfg, hpos, complex_sign_to_zmod2⟩ := frobenius_polynomial_weights.existence_coprime_polys_weight (small_primes_finset p) ω h
  exact complex_sign_to_zmod2 ▸ evaluation_at_six_is_six_or_two hp ha hfg hpos
end R

end entropy_decomposition_determinant.probabilistic_independence_bounds
