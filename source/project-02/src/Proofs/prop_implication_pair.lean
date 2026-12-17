import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

theorem main_result_60 : implication_pair_prop := by
  intro hO k F _ _ _ _ Φ Ψ P f
  unfold Frame.residue_map_abbrev
  congr 1
  have h1 := hO k F Ψ.D Φ.D Ψ.x Ψ.hD
  have h2 := hO k F Φ.D Ψ.D Φ.x Φ.hD
  have ha : Φ.D P.frame_K_of_other_place = Φ.D Ψ.x * Ψ.D P.frame_K_of_other_place := by
    conv_lhs => rw [h1]
    rfl
  have hb : Ψ.D Φ.x * Φ.D Ψ.x = 1 := by
    have := Ψ.hD
    conv_lhs at this => rw [h2]
    exact this
  have kernel_nonzero : Φ.D Ψ.x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hb; exact zero_ne_one hb
  have hc : Ψ.D Φ.x = (Φ.D Ψ.x)⁻¹ := eq_inv_of_mul_eq_one_left hb
  rw [ha, hc]
  ring

end bounded_height_framework.reduced_basis_valuation
