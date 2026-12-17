module
public import Proofs.valuation_frobenius_expansion

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
theorem derivation_pth_power_zero (p : ℕ) [CharP F p] (d : Derivation k F F) (c : F) :
    d (c ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_bound_from_exp (P : place_type_measure_minkowski_constructions k F) {f : F} (rational_in_zmultiples_implies_zero : f ≠ 0) {n : ℤ}
    (hf : P.1 f ≤ WithZero.exp n) : -P.valuation_log_val f ≤ n := by
  rwa [place_type_measure_minkowski_constructions.v_as_polynomial_in_V P rational_in_zmultiples_implies_zero, WithZero.exp_le_exp] at hf

variable {x : F} (hx : dual_separation_condition k x) (P : place_type_measure_minkowski_constructions k F)
include hx

theorem valuation_equality_derivation_preserves_valuation_lt_one_group (f : F) :
    P.1 (dual_derivation k x f) = P.1 (dual_derivation k P.u f) * WithZero.exp (finsupp_valuation k x P) := by
  have hu := underlying_element_is_tangent_vector P
  have kernel_nonzero : dual_derivation k P.u x ≠ 0 := (tangent_vector_iff_differential_nonzero hu).1 hx
  rw [tangent_vector_chain_rule hu hx f, map_mul, place_type_measure_minkowski_constructions.v_as_polynomial_in_V P kernel_nonzero, eq_char_p_frobenius_coefficients hx, valuation_via_derivation, mul_right_comm,
    ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, one_mul]

theorem valuation_bound_transformed {f : F} (hf : P.1 f ≤ 1) :
    P.1 (dual_derivation k x f) ≤ WithZero.exp (finsupp_valuation k x P) := by
  rw [valuation_equality_derivation_preserves_valuation_lt_one_group hx P]
  simpa using mul_le_mul_left (residue_valuation_le_one P hf) (WithZero.exp (finsupp_valuation k x P))

theorem valuation_shift_bound_linear_recurrence_and_polynomial_bounds {f : F} {n : ℤ} (hf : P.1 f ≤ WithZero.exp n) :
    P.1 (dual_derivation k x f) ≤ WithZero.exp (n + 1 + finsupp_valuation k x P) := by
  rcases eq_or_ne f 0 with rfl | rational_in_zmultiples_implies_zero
  · simp
  have h1 := valuation_bound_from_exp P rational_in_zmultiples_implies_zero hf
  rw [valuation_equality_derivation_preserves_valuation_lt_one_group hx P, WithZero.exp_add]
  gcongr
  exact (valuation_shift_bound_char_p_frobenius_coefficients P rational_in_zmultiples_implies_zero).trans (WithZero.exp_le_exp.2 (by omega))

theorem valuation_shift_eq {f : F} (hf : ((P.valuation_log_val f : ℤ) : k) ≠ 0) :
    P.1 (dual_derivation k x f) = P.1 f * WithZero.exp (1 + finsupp_valuation k x P) := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp [place_type_measure_minkowski_constructions.valuation_log_val] at hf
  obtain ⟨hd, add_order_eq_n⟩ := valuation_shift_nonzero_and_val P rational_in_zmultiples_implies_zero hf
  rw [valuation_equality_derivation_preserves_valuation_lt_one_group hx P, place_type_measure_minkowski_constructions.v_as_polynomial_in_V P hd, place_type_measure_minkowski_constructions.v_as_polynomial_in_V P rational_in_zmultiples_implies_zero, add_order_eq_n, ← WithZero.exp_add,
    ← WithZero.exp_add]
  congr 1
  ring

theorem valuation_shift_prime_bound (p : ℕ) [Fact p.Prime] [CharP F p] {f : F} {a : ℤ}
    (hf : P.1 f ≤ WithZero.exp ((p : ℤ) * a)) :
    P.1 (dual_derivation k x f) ≤ WithZero.exp ((p : ℤ) * a + finsupp_valuation k x P) := by
  rcases eq_or_ne f 0 with rfl | rational_in_zmultiples_implies_zero
  · simp
  have h1 := valuation_bound_from_exp P rational_in_zmultiples_implies_zero hf
  obtain ⟨-, hu1, hu0⟩ := place_type_measure_minkowski_constructions.valuation_uniformizer_properties P
  set v := f * P.u ^ ((p : ℤ) * a) with h_composed_bound
  have cons_le_sum_pairs : v ≠ 0 := mul_ne_zero rational_in_zmultiples_implies_zero (zpow_ne_zero _ hu0)
  have hcp : (P.u ^ (-a)) ^ p = P.u ^ (-((p : ℤ) * a)) := by
    rw [← zpow_natCast, ← zpow_mul]
    ring_nf
  have hfv : f = (P.u ^ (-a)) ^ p * v := by
    rw [hcp, h_composed_bound, mul_left_comm, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
  have hv1 : P.1 v ≤ 1 := by
    rw [← place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg, h_composed_bound, place_type_measure_minkowski_constructions.valuation_mul_brunn_minkowski_lattice P rational_in_zmultiples_implies_zero (zpow_ne_zero _ hu0), place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree, hu1]
    omega
  have hD : dual_derivation k P.u f = (P.u ^ (-a)) ^ p * dual_derivation k P.u v := by
    conv_lhs => rw [hfv]
    rw [Derivation.leibniz, derivation_pth_power_zero p, smul_zero, add_zero, smul_eq_mul]
  rw [valuation_equality_derivation_preserves_valuation_lt_one_group hx P, hD, map_mul, hcp, place_type_measure_minkowski_constructions.v_as_polynomial_in_V P (zpow_ne_zero _ hu0), place_type_measure_minkowski_constructions.valuation_pow_additive_valuation_derivation_degree,
    hu1, WithZero.exp_add]
  simp only [mul_one, neg_neg]
  gcongr
  simpa using mul_le_mul_left (residue_valuation_le_one P hv1) (WithZero.exp ((p : ℤ) * a))

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
