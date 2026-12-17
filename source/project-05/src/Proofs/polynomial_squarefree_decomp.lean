module
public import Proofs.algebraic_height_squares

@[expose] public section

namespace valuation_height_bounds_4.diophantine_square_bounded_propositions

open Polynomial

theorem polynomial_squarefree_decomposition_holds : polynomial_squarefree_decomposition := by
  intro f hf
  obtain ⟨w, hw, hq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) f
  set q := IsLocalization.integerNormalization (nonZeroDivisors ℤ) f
  have hw0 : w ≠ 0 := nonZeroDivisors.ne_zero hw
  have zero_character_bounded_denominator : q ≠ 0 := (IsLocalization.integerNormalization_eq_zero_iff le_rfl f).not.mpr hf
  have hu0 : q.content ≠ 0 := content_eq_zero_iff.not.mpr zero_character_bounded_denominator
  obtain ⟨e, c, he, hc⟩ := exists_sq_mul_squarefree (q.content * w)
  have he0 : e ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hu0 hw0 (by simpa using he.symm)
  refine ⟨c, e / w, q.primPart, hc, by positivity, q.isPrimitive_primPart, ?_⟩
  have is_unit_preserved_under_ring_map : C (w : ℚ) * f = C (q.content : ℚ) * q.primPart.map (Int.castRingHom ℚ) := by
    have h := congrArg (Polynomial.map (Int.castRingHom ℚ)) q.eq_C_content_mul_primPart
    rw [Polynomial.map_mul, map_C, ← algebraMap_int_eq, hq, zsmul_eq_mul, ← C_eq_intCast] at h
    simpa using h
  have h_deg : (c : ℚ) * (e / w) ^ 2 = q.content / w := by
    have : ((e ^ 2 * c : ℤ) : ℚ) = ((q.content * w : ℤ) : ℚ) := by rw [he]
    push_cast at this
    field_simp
    linear_combination this
  have hw' : (w : ℚ) ≠ 0 := by exact_mod_cast hw0
  apply mul_left_cancel₀ (C_ne_zero.mpr hw')
  rw [is_unit_preserved_under_ring_map, h_deg, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ hw']

end valuation_height_bounds_4.diophantine_square_bounded_propositions
