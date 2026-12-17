module
public import Proofs.height_bound_chain
public import Proofs.prime_numerical_bounds
public import Proofs.prime_gap_bound

@[expose] public section

namespace valuation_height_bounds_3

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module

theorem main_result_under_three_conditions (c γ : ℕ) (hE : prime_polynomial_bound_statement c γ) (hC : height_bound_from_small_prime_sums)
    (hS : single_curve_height_bound) : torsion_property_statement c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W p hΔ preservation hp hp'
  by_contra h_det_norm_lower_bound
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨-, lam_ge_hundred, hM2, h_vanishing_graded⟩ := prime_lower_and_upper_bounds_from_predicate hd hκ₁ hκ ha hp'
  have hη : 0 < 1 - 5 * κ / 6 := by linarith
  have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have h_approx_bound_12 := height_bound_from_small_prime_sums_implies_lower_bound hC F κ a hκ₁ hκ ha habc (j_invariant_variant W) p hp h_vanishing_graded
    (hS F W (Classical.arbitrary _) p _ hΔ (preservation _) hp lam_ge_hundred hM hM2 h_det_norm_lower_bound)
  have hh : 0 ≤ ht (j_invariant_variant W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hL : 0 ≤ log p := log_natCast_nonneg p
  have h2 : 100 * (1 + a) * log p / (1 - 5 * κ / 6) ≤ 200 * (1 + a) * log p / (1 - 5 * κ / 6) :=
    div_le_div_of_nonneg_right (by nlinarith) hη.le
  have hlt := prime_gap_bound hd hκ₁ hκ ha hh hp' (by linarith)
  have hle := hE F W p hΔ preservation hp h_det_norm_lower_bound
  linarith

theorem extended_result_under_many_conditions (c γ : ℕ) (hE : prime_polynomial_bound_statement c γ)
    (hCE : isogeny_degree_bound c γ) (hR : height_bound_conjecture_valuation_height_bounds_5_3) (hC : height_bound_from_small_prime_sums)
    (hS : single_curve_height_bound)
    (h_intro_5 : pair_of_curves_height_bound) (h_p_bound_3 : isogeny_from_large_prime_and_conditions) (poly_eval_hypothesis : analytic_to_algebraic_isogeny_conjecture_valuation_height_bounds_5_2) :
    isogeny_property_statement c γ := by
  intro F _ _ κ a hκ₁ hκ ha habc W₁ W₂ p hΔ₁ delta_ne_zero hp hp' hcong
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  obtain ⟨h_pow_bound_9, lam_ge_hundred, hM2, h_vanishing_graded⟩ := prime_lower_and_upper_bounds_from_predicate hd hκ₁ hκ ha hp'
  by_cases hnl : no_nontrivial_lattice_scaling W₁ W₂
  · exfalso
    have hη : 0 < 1 - 5 * κ / 6 := by linarith
    have hM : 1 ≤ ⌈8 / (1 - 5 * κ / 6)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h_approx_bound_12 := height_bound_main_proposition_valuation_height_bounds_5_2 hR F κ a hκ₁ hκ ha habc (j_invariant_variant W₁) (j_invariant_variant W₂) p hp h_vanishing_graded
      (h_intro_5 F W₁ W₂ p _ hΔ₁ delta_ne_zero hnl hp lam_ge_hundred hM hM2 hcong)
    have hh₁ : 0 ≤ ht (j_invariant_variant W₁) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hh₂ : 0 ≤ ht (j_invariant_variant W₂) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have hlt := prime_gap_bound hd hκ₁ hκ ha (add_nonneg hh₁ hh₂) hp' (by linarith)
    have hle := hCE F W₁ W₂ p hΔ₁ delta_ne_zero hp hnl hcong
    rw [add_assoc] at hle
    linarith
  · exact poly_eval_hypothesis F W₁ W₂ hΔ₁ delta_ne_zero (h_p_bound_3 F W₁ W₂ p hΔ₁ delta_ne_zero hp h_pow_bound_9 hcong hnl fun preservation ↦
      main_result_under_three_conditions c γ hE hC hS F κ a hκ₁ hκ ha habc W₁ p hΔ₁ preservation hp hp')

end valuation_height_bounds_3
