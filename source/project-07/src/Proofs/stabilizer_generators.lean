module
public import Proofs.modular_valuation_height

@[expose] public section

namespace valuation_height_bounds_4

open UpperHalfPlane ModularGroup
open scoped MatrixGroups

def stabilizer_generators (c : ℕ) : Finset SL(2, ℤ) :=
  if c = 0 then {1, -1, S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)} else {1, -1, S, -S}

theorem special_point_at_zero_equals_rho : special_point_in_upper_half_plane 0 = UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext
  simp [special_point_in_upper_half_plane, UpperHalfPlane.ρ, Complex.ext_iff]

theorem stabilizer_characterization_valuation_height_bounds_5 (c : ℕ) (U : SL(2, ℤ)) :
    U • special_point_in_upper_half_plane c = special_point_in_upper_half_plane c ↔ U ∈ stabilizer_generators c := by
  by_cases hc : c = 0
  · subst hc
    rw [special_point_at_zero_equals_rho]
    simp only [stabilizer_generators, ↓reduceIte]
    exact ModularGroup.stabilizer_ρ
  · have h : special_point_in_upper_half_plane c = UpperHalfPlane.I := by simp [special_point_in_upper_half_plane, hc]
    rw [h]
    simp only [stabilizer_generators, hc, ↓reduceIte]
    exact ModularGroup.stabilizer_I

theorem stabilizer_card_le_six (c : ℕ) : (stabilizer_generators c).card ≤ 6 := by
  unfold stabilizer_generators
  split_ifs
  · exact Finset.card_le_six
  · exact Finset.card_le_four.trans (by norm_num)

theorem stabilizer_contains_identity (c : ℕ) : 1 ∈ stabilizer_generators c := by
  unfold stabilizer_generators
  split_ifs <;> simp

end valuation_height_bounds_4
