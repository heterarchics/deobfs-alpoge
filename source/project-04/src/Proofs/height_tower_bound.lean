import Proofs.abc_inequality_log
import Proofs.height_extension_invariance
import Proofs.normalized_log_height_2

namespace bounded_height_framework.prime_sum_bounded_measurable.height_bound_tower_estimates

open diophantine_approximation_height_bounds NumberField Module IntermediateField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem abs_log_height_equals_ht (x : F) : elliptic_torsion_conjecture.abs_log_height x = ht x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have h := valuation_height_bounds_4.height_invariant_under_extension (L := F) (AdjoinSimple.gen ℚ x)
  rw [AdjoinSimple.algebraMap_gen] at h
  rw [h, elliptic_torsion_conjecture.abs_log_height, absLogHeight₁, absMulHeight₁, dite_eq_left hx, Real.log_rpow (Height.mulHeight₁_pos _), ht,
    Height.logHeight₁_eq_log_mulHeight₁, div_eq_inv_mul]

theorem measure_eq_opaque (x : F) : elliptic_torsion_conjecture.normalized_log_height_elliptic_torsion_conjecture F x = normalized_varying_places_height x := by
  unfold elliptic_torsion_conjecture.normalized_log_height_elliptic_torsion_conjecture elliptic_torsion_conjecture.norm_product_height normalized_varying_places_height
  rw [Real.log_finprod fun v => ?_]
  · congr 1
    refine finsum_congr fun v => ?_
    rw [finsum_eq_if, Valuation.map_sub_swap]
    split_ifs <;> simp
  · split_ifs
    · exact Nat.cast_pos.2 (zero_lt_one.trans (HeightOneSpectrum.one_lt_absNorm v))
    · exact one_pos

def tower_bound_height_bound_tower_estimates (D : ℕ) : ℕ := 2 ^ 2 ^ (5000 * 2 ^ D)

theorem tower_bound_at_least_two (D : ℕ) : 2 ≤ tower_bound_height_bound_tower_estimates D := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2

theorem height_upper_bound_in_finite_field {D : ℕ} (hF : finrank ℚ F ≤ D) (t : F) (h0 : t ≠ 0) (h1 : t ≠ 1) :
    elliptic_torsion_conjecture.abs_log_height t ≤ tower_bound_height_bound_tower_estimates D * (finrank ℚ F : ℝ) ^ 1 * (1 + elliptic_torsion_conjecture.normalized_log_height_elliptic_torsion_conjecture F t + elliptic_torsion_conjecture.normalized_log_discriminant_elliptic_torsion_conjecture F) := by
  have h : cone_small_valuation (finrank ℚ F) (1 / (((0 : ℕ) : ℝ) + 1)) (2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) : ℕ) :=
    bounded_height_framework.opaque_divisibility_property_holds _ 0
  have hle : 2 ^ 2 ^ (2500 * 2 ^ finrank ℚ F * (0 + 2)) ≤ tower_bound_height_bound_tower_estimates D := by
    have := Nat.pow_le_pow_right two_pos hF
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  have H := (h F rfl t h0 h1).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hle) (by linarith)))
  have hA : (2 : ℝ) ≤ tower_bound_height_bound_tower_estimates D := by exact_mod_cast tower_bound_at_least_two D
  have hd : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have hN : 0 ≤ normalized_varying_places_height t := div_nonneg
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hrd : (finrank ℚ F : ℝ) * elliptic_torsion_conjecture.normalized_log_discriminant_elliptic_torsion_conjecture F = Real.log |(discr F : ℝ)| := mul_div_cancel₀ _ (by positivity)
  rw [abs_log_height_equals_ht, measure_eq_opaque, pow_one, mul_assoc, mul_add, hrd]
  rw [show (1 + 1 / (((0 : ℕ) : ℝ) + 1)) = 2 by norm_num] at H
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ 1 + normalized_varying_places_height t))
    (by linarith : (0 : ℝ) ≤ tower_bound_height_bound_tower_estimates D)
  have h4 := mul_le_mul_of_nonneg_right hA hN
  linarith

end bounded_height_framework.prime_sum_bounded_measurable.height_bound_tower_estimates
