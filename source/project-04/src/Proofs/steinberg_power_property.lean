import Proofs.bounded_degree_family_2
import Proofs.bounded_degree_transfer
set_option autoImplicit false
open transcendence_main_conjectures.W Fintype in
theorem transcendence_main_conjectures.delta_integrality_discriminant.V.V_property_from_power_condition (pow : derivation_approximation_framework.steinberg_definition) : transcendence_main_conjectures.V.good_basis_decomposition := by
  refine ⟨fun s => (s + 1) ^ (s + 2), fun s => bounded_by_m.mono (j := 4) (.pow (.step_succ .le_of_le_R) (.step_succ .le_of_le_R)), ?_⟩
  rintro s k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D tangent_struct tb teichmuller_rep_eval ge - ⟨c, -, h⟩
  obtain ⟨a, b⟩ := transcendence_main_conjectures.delta_integrality_discriminant.V.transcendence_basis_degree_transfer pow tangent_struct teichmuller_rep_eval.fg tb teichmuller_rep_eval.tb ge h
  rw [card_sum] at c
  refine ⟨⟨by omega, teichmuller_rep_eval.tb, a⟩, fun I _ _ hI A _ L _ _ _ _ ι power_2 => ?_⟩
  have l : s + s * s ≤ (s + 1) ^ (s + 2) := le_trans (by nlinarith) (Nat.pow_le_pow_right s.succ_pos (Nat.le_add_left 2 s))
  refine ⟨le_trans ?_ l, (b I A L ι power_2).1, (b I A L ι power_2).2.mono ((Nat.pow_le_pow_left s.le_succ _).trans (Nat.pow_le_pow_right s.succ_pos (by omega)))
    (((Nat.mul_le_mul_left s hI).trans (Nat.le_add_left _ _)).trans l)⟩
  rw [card_sum, card_prod]
  exact add_le_add ((Fintype.card_le_of_injective _ Subtype.val_injective).trans (by omega)) (Nat.mul_le_mul hI (by omega))
