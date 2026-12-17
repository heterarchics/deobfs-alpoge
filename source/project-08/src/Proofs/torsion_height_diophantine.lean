module

public import Proofs.diophantine_approx_bounds

@[expose] public section

namespace valuation_height_bounds_4.diophantine_approximation_and_torsion

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

def exponent_51 : ℕ := 2 ^ 51

def two_pow_62 : ℕ := 2 ^ 62

def sum_inv_norm_pow_le_25_diophantine_approximation_and_torsion_2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∑' n : Fin 2 → ℤ, (‖n‖ ^ k)⁻¹ ≤ 25

def discriminant_bound_by_rho (C : ℕ) : Prop :=
  ∀ (L : PeriodPair) (ρ : ℝ), 0 < ρ → (∀ ω ∈ L.lattice, ω ≠ 0 → ρ ≤ ‖ω‖) →
    ‖L.g₂ ^ 3 - 27 * L.g₃ ^ 2‖ ≤ C / ρ ^ 12

def main_implication_1_diophantine_approximation_and_torsion : Prop := sum_inv_norm_pow_le_25_diophantine_approximation_and_torsion_2 → discriminant_bound_by_rho exponent_51

def torsion_point_height_bound_diophantine_approximation_and_torsion (C : ℕ) : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) (T : W.toAffine.Point), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    addOrderOf T = p →
      1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖W.c₄ ^ 3 / W.Δ‖ * ‖division_polynomial_product W p T‖

def main_implication_2_diophantine_approximation_and_torsion : Prop :=
  existence_of_period_pair_valuation_height_bounds_5_2 → p_isogeny_lattice_discriminant_identity → discriminant_bound_by_rho exponent_51 → lattice_norm_lower_bound_by_height_valuation_height_bounds_5_2 →
    torsion_point_height_bound_diophantine_approximation_and_torsion two_pow_62

def number_field_torsion_height_bound (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : weierstrass_points_algebraic_closure W) (ρ : F), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    algebraMap F (AlgebraicClosure F) ρ = division_polynomial_product (W.baseChange (AlgebraicClosure F)) p T →
      ∀ σ : F →+* ℂ, 1 ≤ (C : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ (j_invariant_variant W)‖ * ‖σ ρ‖

def complex_to_number_field_transfer_diophantine_approximation_and_torsion : Prop :=
  weierstrass_point_map_commutes_valuation_height_bounds_5_2 → ∀ C : ℕ, torsion_point_height_bound_diophantine_approximation_and_torsion C → number_field_torsion_height_bound C

def j_invariant_height_bound_diophantine_approximation_and_torsion (B C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j ρ : F), p.Prime → 3 ≤ p →
    ρ ≠ 0 → (∀ w, valuation_bound_rho_in_terms_of_j p j ρ w) →
    (∀ σ : F →+* ℂ, 1 ≤ (B : ℝ) * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) →
      j_point_height j ≤ 2 / (p + 1) * ht j + C

def main_implication_3_diophantine_approximation_and_torsion : Prop := flat_valuation_identities → j_invariant_height_bound_diophantine_approximation_and_torsion two_pow_62 constant_eighty

def valuation_divisibility_height_bound_diophantine_approximation_and_torsion_3 (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ℕ) (j : F), p.Prime →
    (∀ v : HeightOneSpectrum (𝓞 F), local_deficiency v j < 0 → (p : ℤ) ∣ local_deficiency v j ∨
      -((p : ℤ) ^ 2 - 1) * local_deficiency v j ≤ 12 * local_deficiency v (p : F)) →
      j_point_height j ≤ 1 / p * ht j + C

def main_implication_4_diophantine_approximation_and_torsion : Prop := flat_valuation_identities → valuation_divisibility_height_bound_diophantine_approximation_and_torsion_3 constant_eighty

def curve_j_invariant_height_bound_zmultiples (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (T : weierstrass_points_algebraic_closure W), W.Δ ≠ 0 → p.Prime → 3 ≤ p → addOrderOf T = p →
    (∀ σ, galois_action_on_weierstrass_points W σ T ∈ AddSubgroup.zmultiples T) →
      j_point_height (j_invariant_variant W) ≤ 2 / (p + 1) * ht (j_invariant_variant W) + C

def curve_j_invariant_height_bound_galois (C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ)
    (L : IntermediateField F (AlgebraicClosure F)), W.Δ ≠ 0 → p.Prime → 3 ≤ p →
    FiniteDimensional F L → IsGalois F L → ¬ p ∣ finrank F L →
    (∀ σ ∈ L.fixingSubgroup, ∀ T : weierstrass_points_algebraic_closure W, p • T = 0 → galois_action_on_weierstrass_points W σ T = T) →
      j_point_height (j_invariant_variant W) ≤ 1 / p * ht (j_invariant_variant W) + C

def main_implication_5_diophantine_approximation_and_torsion_3 : Prop :=
  galois_representation_from_torsion_valuation_height_bounds_5_3 → galois_correspondence_from_representation_valuation_height_bounds_5_2 → p_torsion_product_number_field_valuation_height_bounds_5_3 → galois_group_eigenvalue_or_full →
    ∀ C : ℕ, curve_j_invariant_height_bound_zmultiples C → curve_j_invariant_height_bound_galois C → height_bound_property_C C

def main_implication_6_diophantine_approximation_and_torsion : Prop :=
  height_bound_property_C constant_eighty → height_decomposition_bound_valuation_height_bounds_5 → ∀ A : ℕ → ℕ → ℕ,
    (∀ d, height_bound_with_error_term_valuation_height_bounds_5 d (1 / 3600) (A d 3599)) → height_bound_property_B (linear_transform_A A)

def abc_implies_miyaoka_diophantine_approximation_and_torsion_2 : Prop :=
  ∀ A : ℕ → ℕ → ℕ, height_bound_property_B (linear_transform_A A) → height_bound_by_H (scaled_offset_computation A)

def height_bound_conjecture_diophantine_approximation_and_torsion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (H : ℕ) (x : F), ht x ≤ H →
    bounded_degree_integer_polynomial_annihilator (finrank ℚ F) (bound_27_pow_dH_pow_d (finrank ℚ F) H) x

def szpiro_implies_height_bound_diophantine_approximation_and_torsion_3 : Prop := flat_valuation_identities → height_bound_conjecture_diophantine_approximation_and_torsion

def finite_solution_set_bound_diophantine_approximation_and_torsion : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (d c : ℕ),
    {x : F | bounded_degree_integer_polynomial_annihilator d c x}.encard ≤ bound_d_times_odd_pow d c

def valuation_bound_weierstrass_diophantine_approximation_and_torsion : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (W : WeierstrassCurve F),
    W.Δ ≠ 0 → minimal_at_v v W → v.valuation F W.Δ = 1 ∨ v.valuation F W.c₄ = 1 → reduction_type_at_v v W ≤ 1

def coprime_disc_c4_vanishing : Prop :=
  ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 → IsCoprime W.Δ W.c₄ → curve_conductor_height (W.baseChange ℚ) = 0

def valuation_bound_implies_coprime_vanishing_diophantine_approximation_and_torsion_3 : Prop := valuation_bound_weierstrass_diophantine_approximation_and_torsion → coprime_disc_c4_vanishing

def coprime_vanishing_implies_exponential_bound : Prop :=
  coprime_disc_c4_vanishing → ∀ B : ℕ → ℕ, height_bound_property_B B → bounded_coprimality_discriminant_bound (3 ^ B 1)

def exponential_bound_implies_fermat : Prop :=
  ∀ M : ℕ, bounded_coprimality_discriminant_bound M → good_reduction_for_large_primes (M + 1)

def approximation_implies_fermat_shift_diophantine_approximation_and_torsion_3 : Prop :=
  height_log_bound_for_rationals_valuation_height_bounds_5_3 → height_bound_property_C constant_eighty → ∀ k : ℕ, 1 ≤ k → curve_coefficient_bound_via_hall (1 / 83) k →
    good_reduction_for_large_primes (bound_2_pow_1800_times_k_pow_13 k + 1)

end valuation_height_bounds_4.diophantine_approximation_and_torsion
