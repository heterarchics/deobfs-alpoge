module
public import Proofs.place_norm_weight_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.main_hypotheses_bundle_main_approximation_theorem
open NumberField Module bounded_height_framework.distance_completeness

variable {F : Type} [Field F] [NumberField F]
private theorem max_self_inv_ge_one {a : ℝ} (ha : 0 < a) : 1 ≤ max a a⁻¹ := by
  rcases le_total a 1 with h | h
  · exact le_max_of_le_right (one_le_inv₀ ha |>.mpr h)
  · exact le_max_of_le_left h

theorem val_norm_mul (w : valuation_subring_data_reduced_basis_valuation F) (x y : F) : w.norm (x * y) = w.norm x * w.norm y := by
  rcases w with v | v
  · simp only [valuation_subring_data_reduced_basis_valuation.norm, map_mul, mul_pow]
  · simp only [valuation_subring_data_reduced_basis_valuation.norm, map_mul]

theorem val_norm_inv (w : valuation_subring_data_reduced_basis_valuation F) (x : F) : w.norm x⁻¹ = (w.norm x)⁻¹ := by
  rcases w with v | v
  · simp only [valuation_subring_data_reduced_basis_valuation.norm, map_inv₀, inv_pow]
  · simp only [valuation_subring_data_reduced_basis_valuation.norm, map_inv₀]

theorem norm_nonneg_schneider_lakserman_estimate (w : valuation_subring_data_reduced_basis_valuation F) (x : F) : 0 ≤ w.norm x := by
  rcases w with v | v
  · exact pow_nonneg (apply_nonneg v x) _
  · exact apply_nonneg v x

theorem val_norm_eq_zero_iff (w : valuation_subring_data_reduced_basis_valuation F) (x : F) : w.norm x = 0 ↔ x = 0 := by
  rcases w with v | v
  · simp only [valuation_subring_data_reduced_basis_valuation.norm, pow_eq_zero_iff InfinitePlace.mult_ne_zero, map_eq_zero]
  · simp only [valuation_subring_data_reduced_basis_valuation.norm, map_eq_zero]

theorem val_norm_add_le_max (w : valuation_subring_data_reduced_basis_valuation F) (x y : F) : w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y) := by
  rcases w with v | v
  · have h2 : valuation_subring_data_reduced_basis_valuation.norm (.inl v : valuation_subring_data_reduced_basis_valuation F) ((((2 : ℕ+) : ℕ) : F)) = 2 ^ v.mult := by
      have h := InfinitePlace.map_natCast v 2
      simp only [Nat.cast_ofNat] at h
      simp [valuation_subring_data_reduced_basis_valuation.norm, h]
    have hb : (2 : ℝ) ^ v.mult ≤ valuation_subring_data_reduced_basis_valuation.bound (.inl v : valuation_subring_data_reduced_basis_valuation F) 2 := by
      rw [valuation_subring_data_reduced_basis_valuation.bound, h2]; exact le_max_left _ _
    have hx := apply_nonneg v x
    have hy := apply_nonneg v y
    have hmax : max (v x) (v y) ^ v.mult ≤ max (v x ^ v.mult) (v y ^ v.mult) := by
      rcases max_choice (v x) (v y) with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    have distance_triangle_ineq : v (x + y) ≤ 2 * max (v x) (v y) := by
      calc v (x + y) ≤ v x + v y := v.1.add_le x y
        _ ≤ max (v x) (v y) + max (v x) (v y) := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (v x) (v y) := by ring
    calc valuation_subring_data_reduced_basis_valuation.norm (.inl v : valuation_subring_data_reduced_basis_valuation F) (x + y) = v (x + y) ^ v.mult := rfl
      _ ≤ (2 * max (v x) (v y)) ^ v.mult := pow_le_pow_left₀ (apply_nonneg v _) distance_triangle_ineq _
      _ = 2 ^ v.mult * max (v x) (v y) ^ v.mult := mul_pow _ _ _
      _ ≤ valuation_subring_data_reduced_basis_valuation.bound (.inl v : valuation_subring_data_reduced_basis_valuation F) 2 * max (v x ^ v.mult) (v y ^ v.mult) :=
        mul_le_mul hb hmax (pow_nonneg (le_max_of_le_left hx) _)
          ((pow_nonneg (by norm_num) _).trans hb)
  · have hpos : 0 < valuation_subring_data_reduced_basis_valuation.norm (.inr v : valuation_subring_data_reduced_basis_valuation F) ((((2 : ℕ+) : ℕ) : F)) := by
      exact FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (PNat.ne_zero 2))
    have hb : 1 ≤ valuation_subring_data_reduced_basis_valuation.bound (.inr v : valuation_subring_data_reduced_basis_valuation F) 2 := max_self_inv_ge_one hpos
    have hm : 0 ≤ max (v x) (v y) := le_max_of_le_left (apply_nonneg v x)
    calc valuation_subring_data_reduced_basis_valuation.norm (.inr v : valuation_subring_data_reduced_basis_valuation F) (x + y) = v (x + y) := rfl
      _ ≤ max (v x) (v y) := FinitePlace.add_le v x y
      _ = 1 * max (v x) (v y) := (one_mul _).symm
      _ ≤ valuation_subring_data_reduced_basis_valuation.bound (.inr v : valuation_subring_data_reduced_basis_valuation F) 2 * max (v x) (v y) := mul_le_mul_of_nonneg_right hb hm
end bounded_height_framework.distance_completeness.main_hypotheses_bundle_main_approximation_theorem
