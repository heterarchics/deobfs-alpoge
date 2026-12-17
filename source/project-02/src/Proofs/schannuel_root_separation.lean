import Proofs.quadratic_norm_approximation
import Proofs.mobius_lift_polynomial
import Proofs.root_norm_product_identities

noncomputable section

open NumberField Module Polynomial

namespace bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
open adelic_structure

open mobius_lift_polynomial in
theorem instance_schannuel_implication_chain_2 : mobius_lift_polynomial := by
  intro e he
  have hn : 0 < 2 * e := by omega
  obtain ⟨B, hB, hB'⟩ := product_norm_bound_mobius_lift_polynomial hn
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = 4 ^ (2 * (2 * e) + 1) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (2 ^ (2 * e + 1)) ^ (2 * e + 1) := ⟨_, rfl⟩
  have imaginary_part_inequality : 1 ≤ a := ha ▸ one_le_pow₀ (by norm_num)
  have hb1 : 1 ≤ b := hb ▸ one_le_pow₀ (one_le_pow₀ one_le_two)
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le imaginary_part_inequality hb1
  have hle : B ≤ a * b * B := le_mul_of_one_le_left (by linarith) hab
  refine ⟨a * b * B, hB.trans hle, fun t ht => ?_⟩
  have height_of_finite_family_nonneg : 0 < t := by linarith
  have htc : (t : ℂ) ≠ 0 := by exact_mod_cast height_of_finite_family_nonneg.ne'
  obtain ⟨z, hz⟩ := lift_splits hn (t : ℂ)
  obtain ⟨h1, h2⟩ := hB' t (hle.trans ht) z hz
  have h3 := product_root_norm_formula hn (even_two_mul e) htc hz
  rw [Complex.norm_real, Real.norm_of_nonneg height_of_finite_family_nonneg.le, ← ha, ← hb] at h3
  have hP : 0 ≤ ∏ i, ∏ j ∈ Finset.Ioi i, ‖mobius_transform_mobius_lift_polynomial (z i) - mobius_transform_mobius_lift_polynomial (z j)‖ ^ 2 := by positivity
  have hQ : 0 ≤ ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ := by positivity
  have ideal_restriction_norm_bound : t ≤ a * b * B * ∏ i, ∏ j ∈ Finset.Ioi i, ‖mobius_transform_mobius_lift_polynomial (z i) - mobius_transform_mobius_lift_polynomial (z j)‖ ^ 2 := by
    generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖mobius_transform_mobius_lift_polynomial (z i) - mobius_transform_mobius_lift_polynomial (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ height_of_finite_family_nonneg
    calc t * t = t ^ 2 := (sq t).symm
      _ ≤ B * Q := h1
      _ ≤ B * (b * Q) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hQ hb1) (by linarith)
      _ = t * (a * B * P) := by rw [← h3]; ring
      _ ≤ t * (a * b * B * P) := by gcongr; exact le_mul_of_one_le_right (by linarith) hb1
  refine ⟨fun i => mobius_transform_mobius_lift_polynomial (z i), poly_factorization_under_lift htc hz fun i j hij => ?_, ideal_restriction_norm_bound, ?_⟩
  · by_contra kernel_nonzero
    have h0 : ‖mobius_transform_mobius_lift_polynomial (z i) - mobius_transform_mobius_lift_polynomial (z j)‖ = 0 := norm_eq_zero.2 (sub_eq_zero.2 hij)
    rw [pairwise_norm_product_reindexing fun i => mobius_transform_mobius_lift_polynomial (z i), Finset.prod_eq_zero (Finset.mem_univ i)
      (Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm kernel_nonzero, Finset.mem_univ j⟩) h0)] at ideal_restriction_norm_bound
    linarith
  · generalize ∏ i, ∏ j ∈ Finset.Ioi i, ‖mobius_transform_mobius_lift_polynomial (z i) - mobius_transform_mobius_lift_polynomial (z j)‖ ^ 2 = P at *
    generalize ∏ i, ‖((2 * e : ℕ) : ℂ) + 2 * z i - (2 * e : ℕ) * z i ^ 2‖ = Q at *
    refine le_of_mul_le_mul_left ?_ height_of_finite_family_nonneg
    calc t * P ≤ t * a * P := by gcongr; exact le_mul_of_one_le_right height_of_finite_family_nonneg.le imaginary_part_inequality
      _ = b * Q := h3
      _ ≤ b * (B * t ^ 2) := by gcongr
      _ ≤ a * (b * (B * t ^ 2)) := le_mul_of_one_le_left (by positivity) imaginary_part_inequality
      _ = t * (a * b * B * t) := by ring

end bounded_height_framework.height_bound_conjectures_2.adelic_transcendence_setup
