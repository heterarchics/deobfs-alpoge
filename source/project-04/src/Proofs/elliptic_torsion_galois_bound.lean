import Proofs.sequence_property_preserve
import Proofs.tower_exp_torsion_bound
import Proofs.height_bound_exponential_estimates

namespace bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds

open valuation_height_bounds_4 valuation_height_bounds_4.entropy_structure bounded_height_framework.prime_sum_bounded_measurable.height_bound_tower_estimates Module

theorem tower_bound_monotonicity {D D' : ℕ} (h : D ≤ D') : elliptic_torsion_conjecture.height_bound_hypothesis_elliptic_torsion_conjecture D (tower_bound_height_bound_tower_estimates D') 1 :=
  fun _ _ _ hF t h0 h1 => height_upper_bound_in_finite_field (hF.trans h) t h0 h1

theorem tower_bound_at_least_one (D : ℕ) : (1 : ℝ) ≤ tower_bound_height_bound_tower_estimates D :=
  Nat.one_le_cast.2 (one_le_two.trans (tower_bound_at_least_two D))

theorem additive_order_bounded_by_tower_bound : add_order_bound_j_invariant_torsion tower_bound_exponential_height_bound_tower_estimates :=
  additive_order_bound_from_elliptic_curve_hypothesis fun _ _ _ _ _ _ _ hm h_span_insert hN =>
    height_bound_via_analytic_inequality (tower_bound_at_least_one _) (tower_bound_monotonicity (Nat.mul_le_mul_left 6 hm)) h_span_insert hN

theorem torsion_bound_by_field_degree (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (N : ℕ) (h_span_insert : ¬ elliptic_torsion_conjecture.has_rational_isogeny W) (hN : elliptic_torsion_conjecture.has_galois_stable_order W N) : N ≤ tower_bound_exponential_height_bound_tower_estimates (finrank ℚ K) := by
  have h1 : (N : ℝ) ≤ 6 * (10 ^ 1800) ^ 2 * (2 * 180 * (elliptic_torsion_conjecture.explicit_torsion_bound (tower_bound_height_bound_tower_estimates (6 * finrank ℚ K)) 1
      (finrank ℚ K) : ℝ) ^ (elliptic_torsion_conjecture.large_exponent_constant + 2)) ^ (2 * 180 : ℝ) :=
    elliptic_torsion_conjecture.residue_map_valuation_subring.main_torsion_bound_unconditional _ 1 (tower_bound_at_least_one _) K (tower_bound_monotonicity le_rfl) W N h_span_insert hN
  rw [show (2 * 180 : ℝ) = (360 : ℕ) by norm_num, Real.rpow_natCast] at h1
  refine le_trans ?_ (tower_bound_via_exponential_inequality le_rfl)
  generalize elliptic_torsion_conjecture.large_exponent_constant + 2 = k at h1 ⊢
  exact_mod_cast h1

end bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds

theorem weierstrass_torsion_galois_main_result : weierstrass_torsion_galois_property :=
  bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds.torsion_bound_from_composite_hypothesis
    (bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds.sequence_property_preservation_effective_torsion_bounds _ bounded_height_framework.prime_sum_bounded_measurable.effective_torsion_bounds.additive_order_bounded_by_tower_bound)
