module

public import Proofs.sieve_weighted_measure
public import Proofs.zmod_encode_decode
public import Proofs.measure_convolution_sieve

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.jacobian_chart_compatibility_lifting.carry_overflow_bound

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

theorem carry_count_bound_carry_overflow_bound {Q Q₂ : ℕ} [NeZero Q₂] {B₂ : product_finite_type → ZMod Q₂} (hB : uniform_random_variable B₂) {V : product_finite_type → ℕ}
    (hV : ∀ o, V o < Q) :
    probability_x (fun o => (((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) ≤ (Q : ℝ) / Q₂ := by
  classical
  have himp : ∀ o, ((((B₂ o + (V o : ZMod Q₂)).val : ℕ) : ℤ) ≠ ((B₂ o).val : ℤ) + (V o : ℤ)) →
      Q₂ ≤ (B₂ o).val + Q := by
    intro o h
    by_contra hlt
    push_neg at hlt
    have h_pair_rational : V o < Q₂ := by have := hV o; omega
    have boolean_component_weight : ((V o : ℕ) : ZMod Q₂).val = V o := ZMod.val_natCast_of_lt h_pair_rational
    have hsum : (B₂ o).val + ((V o : ℕ) : ZMod Q₂).val < Q₂ := by rw [boolean_component_weight]; have := hV o; omega
    apply h
    rw [ZMod.val_add_of_lt hsum, boolean_component_weight]
    push_cast
    ring
  refine le_trans (additive_combinatorics_sieve.monotone_additive_combinatorics_sieve_4 himp) ?_
  have hc := additive_combinatorics_sieve.zmod_encode_decode.outer_measure_fintype_bound hB (fun b : ZMod Q₂ => Q₂ ≤ b.val + Q) Q (by
    intro _
    calc (Finset.univ.filter fun b : ZMod Q₂ => Q₂ ≤ b.val + Q).card
        ≤ (Finset.Ico (Q₂ - Q) Q₂).card := by
          refine Finset.card_le_card_of_injOn ZMod.val (fun b hb => ?_) (fun b _ b' _ h => ZMod.val_injective Q₂ h)
          have hb' := (Finset.mem_filter.1 hb).2
          have hlt := ZMod.val_lt b
          simp only [Finset.coe_Ico, Set.mem_Ico]
          omega
      _ = Q₂ - (Q₂ - Q) := Nat.card_Ico _ _
      _ ≤ Q := by omega)
  rwa [ZMod.card] at hc

end spectral_character_approximation.jacobian_chart_compatibility_lifting.carry_overflow_bound
