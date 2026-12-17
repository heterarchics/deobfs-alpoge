module
public import Proofs.height_valuation_decomposition

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_valuation_decomposition

open NumberField IsDedekindDomain

private theorem with_zero_log_order_characterization {a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) :
    (a ≤ 1 ↔ WithZero.log a ≤ 0) ∧ (a = 1 ↔ WithZero.log a = 0) ∧
      (a < 1 ↔ WithZero.log a < 0) := by
  have h := WithZero.exp_log ha
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_inj
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp

theorem valuation_le_iff_val_ge_zero_height_valuation_decomposition_3 : valuation_le_iff_val_ge_zero_height_valuation_decomposition_2 := by
  intro F _ _ v x hx
  have boolean_component_weight : v.valuation F x ≠ 0 := by simpa using hx
  obtain ⟨h1, h2, h3⟩ := with_zero_log_order_characterization boolean_component_weight
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> simp [local_deficiency]

end bounded_height_framework.height_valuation_decomposition
