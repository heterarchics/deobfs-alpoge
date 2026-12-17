module

public import Proofs.rational_point_cardinality_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.cardinality_bounds_decomposition
open MvPolynomial

namespace power_product_simplification_2

theorem power_exponent_inequality {X : ℝ} (hX : 1 ≤ X) (N g : ℕ) :
    (X ^ N) ^ (1 / ((2 * (g + 1) * N : ℕ) + 1 : ℝ)) ≤ X ^ (1 / (2 * (g + 1)) : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
  apply Real.rpow_le_rpow_of_exponent_le hX
  have hg : (0 : ℝ) < 2 * ((g : ℝ) + 1) := by positivity
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  push_cast
  rw [mul_one_div, div_le_div_iff₀ (by positivity) hg]
  nlinarith

theorem power_product_simplification {X : ℝ} (hX : 1 ≤ X) (g : ℕ) :
    X ^ (1 / (2 * (g + 1)) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ) = X ^ (1 / (g + 1) : ℝ) := by
  rw [← Real.rpow_add (by linarith)]
  congr 1
  have hg : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  field_simp
  ring

end power_product_simplification_2

open power_product_simplification_2 in
theorem polynomial_interpolation_cardinality_bound_proof : power_product_simplification_2 := by
  intro K₀ m N g X S hK hX ⟨D, q, H, φ, hDN, hq, hcoeff, hnot, h0, hH, hS, last_component_2⟩
  have h_exp_decay_bound : 1 ≤ X ^ N := one_le_pow₀ hX
  have h_clearable_product : D ≤ 2 * (g + 1) * N := hDN.trans (Nat.le_mul_of_pos_left N (by omega))
  have ha : 0 ≤ X ^ (1 / (2 * (g + 1)) : ℝ) := Real.rpow_nonneg (by linarith) _
  have det_ne_zero_4 : (S.card : ℝ) ≤ N * (S.image φ).card := by
    have : S.card ≤ N * (S.image φ).card := by
      rw [Finset.card_eq_sum_card_image φ S]
      calc ∑ w ∈ S.image φ, (S.filter fun x => φ x = w).card ≤ ∑ _w ∈ S.image φ, N :=
            Finset.sum_le_sum fun w _ => last_component_2 w
        _ = N * (S.image φ).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    exact_mod_cast this
  have hT : ∀ h ∈ H, (((S.image φ).filter fun w => eval w q = h).card : ℝ) ≤
      K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ) := by
    intro h hh
    refine (hK (2 * (g + 1) * N) D h_clearable_product (X ^ N) h_exp_decay_bound q h _ hq (by rintro rfl; exact h0 hh) hcoeff hnot ?_).trans
      (mul_le_mul_of_nonneg_left (power_exponent_inequality hX N g) (Nat.cast_nonneg _))
    intro z hz
    obtain ⟨coordinate_satisfies_H, hz2⟩ := Finset.mem_filter.1 hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 coordinate_satisfies_H
    exact ⟨(hS x hx).1, hz2⟩
  have h_zero_locus_prop : S.image φ ⊆ H.biUnion fun h => (S.image φ).filter fun w => eval w q = h := by
    intro w hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hw
    exact Finset.mem_biUnion.2 ⟨_, (hS x hx).2, Finset.mem_filter.2 ⟨hw, rfl⟩⟩
  have himage : ((S.image φ).card : ℝ) ≤ H.card * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ)) := by
    calc ((S.image φ).card : ℝ)
        ≤ ∑ h ∈ H, (((S.image φ).filter fun w => eval w q = h).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card h_zero_locus_prop).trans Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ H, K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ) := Finset.sum_le_sum hT
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_pow_le_9 : 0 ≤ (K₀ (2 * (g + 1) * N) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) ha
  calc (S.card : ℝ) ≤ N * (S.image φ).card := det_ne_zero_4
    _ ≤ N * (H.card * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left himage (Nat.cast_nonneg N)
    _ ≤ N * ((N * X ^ (1 / (2 * (g + 1)) : ℝ)) * (K₀ (2 * (g + 1) * N) * X ^ (1 / (2 * (g + 1)) : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH h_pow_le_9) (Nat.cast_nonneg N)
    _ = N * (N * K₀ (2 * (g + 1) * N)) * (X ^ (1 / (2 * (g + 1)) : ℝ) * X ^ (1 / (2 * (g + 1)) : ℝ)) := by ring
    _ = N * (N * K₀ (2 * (g + 1) * N)) * X ^ (1 / (g + 1) : ℝ) := by rw [power_product_simplification hX g]

end bounded_height_framework.divisor_bound_lattice_geometry.cardinality_bounds_decomposition
