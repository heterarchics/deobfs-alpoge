module
public import Proofs.elliptic_integral_points

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.Integral
open NumberField Height Module Polynomial bounded_height_framework.V diophantine_approximation_height_bounds valuation_height_bounds_4.heights_valuations_kahler

private lemma height_of_square_formula {F : Type} [Field F] [NumberField F] (t : F) :
    normalized_log_height_integral_point_heights 1 (t ^ 2) 0 = ht t / 3 := by
  have boolean_component_weight : ![(0 : F) ^ 6, 1 ^ 3, (t ^ 2) ^ 2] = ![0, 1, t ^ 4] := by
    ext i; fin_cases i <;> simp; ring
  unfold normalized_log_height_integral_point_heights ht
  rw [boolean_component_weight, logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_pow]
  push_cast
  field_simp
  ring

private lemma ht_invariant_under_ring_hom (filtration_shift_parameters : height_properties_and_invariance) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (t : F) (height_of_finite_family_nonneg : 4 + 27 * t ^ 4 ≠ 0) : ht (f t) = ht t := by
  obtain ⟨C, -, h⟩ := filtration_shift_parameters
  have hd : 4 * (1 : F) ^ 3 + 27 * (t ^ 2) ^ 2 ≠ 0 := by
    convert height_of_finite_family_nonneg using 1; ring
  have h1 := (h F 1 (t ^ 2) 0 t (by ring) hd).2.2.2.2 E f
  rw [map_one, map_pow, map_zero, height_of_square_formula, height_of_square_formula] at h1
  linarith

theorem ht_invariant_under_ring_hom_general (filtration_shift_parameters : height_properties_and_invariance) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (z : F) : ht (f z) = ht z := by
  by_cases h0 : 4 + 27 * z ^ 4 = 0
  · have hz : z ≠ 0 := by
      rintro rfl; norm_num at h0
    have hi : 4 + 27 * z⁻¹ ^ 4 ≠ 0 := by
      intro h'
      have h'' : 4 * z ^ 4 + 27 = 0 := by
        have h_z_support : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
        field_simp at h'
        linear_combination h'
      have h_seventy_one_three_zero : (713 : F) = 0 := by linear_combination 27 * h'' - 4 * h0
      norm_num at h_seventy_one_three_zero
    have key := ht_invariant_under_ring_hom filtration_shift_parameters f z⁻¹ hi
    rw [map_inv₀] at key
    unfold ht at key ⊢
    rwa [logHeight₁_inv, logHeight₁_inv] at key
  · exact ht_invariant_under_ring_hom filtration_shift_parameters f z h0

end valuation_height_bounds_4.Integral
