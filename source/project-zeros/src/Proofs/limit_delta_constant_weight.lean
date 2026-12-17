module

public import Proofs.limiting_density_stabilization
public import Proofs.gl2_polynomial_action
import Proofs.frobenius_weight_limit

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds

section R
variable {p : ℕ} [Fact p.Prime]
theorem coprime_poly_value_at_six (hp : 7 ≤ p) {a : ℕ} (ha : Even a) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) (hpos : 0 < global_weighted_sum (fun _ => a) (small_primes_finset p) f g) :
    reduce_modulo_place f g ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      reduce_modulo_place f g ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) :=
  frobenius_polynomial_weights.coprime_eval_six_is_two_or_six hp ha h hpos
variable (N : Finset (OnePoint (ZMod p))) (ω : ℝ≥0)
theorem formula_large_card (h₁ : 2 ≤ (N.card : ℝ) * ω) (h₂ : ω ≤ 1) :
    (limit_delta_constant_weight N ω : ℝ) = N.card * ω - 2 ∧ (0 < limit_delta_constant_weight N ω → transform_state N ω = id) := by
  have hd := frobenius_polynomial_weights.limit_delta_constant_weight_formula N ω h₁ h₂
  refine ⟨hd, fun h0 => (frobenius_polynomial_weights.exact_formula_when_positive N ω ?_).2⟩
  have hω : (ω : ℝ) ≤ 1 := h₂
  rw [min_eq_left (by linarith)]
  linarith [NNReal.coe_pos.2 h0]

theorem formula_card_three (h3 : N.card = 3) (h₁ : 1 ≤ ω) (h₂ : 3 * ω ≤ 4) :
    (limit_delta_constant_weight N ω : ℝ) = 4 - 3 * ω ∧ (0 < limit_delta_constant_weight N ω → transform_state N ω = id) := by
  have hd := frobenius_polynomial_weights.card_eq_three_weighted_bound N ω h3 h₁ h₂
  refine ⟨hd, fun h0 => (frobenius_polynomial_weights.exact_formula_when_positive N ω ?_).2⟩
  have hω : (1 : ℝ) ≤ ω := h₁
  rw [min_eq_right (by linarith), h3]
  push_cast
  linarith [NNReal.coe_pos.2 h0]

theorem upper_bound_card_three (h3 : N.card = 3)
    (h : ∀ i : ℤ, ¬ (2 * (p : ℝ) ^ i < 3 * ω ∧ 3 * (ω : ℝ) < 4 * (p : ℝ) ^ i)) :
    5 * limit_delta_constant_weight N ω ≤ 3 * ω := by
  rw [← NNReal.coe_le_coe]
  push_cast
  linarith [frobenius_polynomial_weights.card_three_no_gap_upper_bound N ω h3 h]

theorem value_at_six (hp : 7 ≤ p) (h : 0 < limit_delta_constant_weight (small_primes_finset p) ω) :
    transform_state (small_primes_finset p) ω ((6 : ZMod p) : OnePoint _) = (6 : ZMod p) ∨
      transform_state (small_primes_finset p) ω ((6 : ZMod p) : OnePoint _) = (2 : ZMod p) := by
  obtain ⟨a, f, g, ha, hc, hg, boolean_component_weight⟩ := frobenius_polynomial_weights.positive_implies_existence (small_primes_finset p) ω h
  exact boolean_component_weight ▸ coprime_poly_value_at_six hp ha hc hg

end R

end entropy_decomposition_determinant.probabilistic_independence_bounds
