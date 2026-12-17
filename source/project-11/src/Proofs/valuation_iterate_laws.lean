import Proofs.hensel_lift_root
import Proofs.valuation_frobenius_coefficients

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_unit_le_one (P : place_type_measure_minkowski_constructions k F) : P.1 P.u ≤ 1 := by
  rw [P.valuation_uniformizer_properties.1]
  exact WithZero.exp_le_one_iff.2 (by norm_num)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_eval_algebra_map_eq_id (P : place_type_measure_minkowski_constructions k F) (a : k) : P.ev (algebraMap k F a) = a :=
  P.valuation_residue_unique (by simp)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_div_unit_le_one (P : place_type_measure_minkowski_constructions k F) {y : F} (hy : P.1 y < 1) :
    P.1 (y / P.u) ≤ 1 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hu := P.valuation_uniformizer_properties
  have hpos := (P.int_valuation_of_residue_char_positive hy0).2 hy
  rw [← P.nonneg_int_valuation_when_val_le_one, div_eq_mul_inv, ← zpow_neg_one,
    P.valuation_mul_valuation_padic_decomposition hy0 (zpow_ne_zero _ hu.2.2), P.valuation_pow_additive_valuation_derivation_degree, hu.2.1]
  omega

private theorem valuation_iterate_preserves_bound (P : place_type_measure_minkowski_constructions k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    P.1 (newton_iteration_sequence P r n) ≤ 1 := by
  induction n with
  | zero => exact hr
  | succ n ih => exact valuation_div_unit_le_one P (P.valuation_sub_algebra_map_lt_one ih)

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_iterate_additive_index (P : place_type_measure_minkowski_constructions k F) (g : F) (a b : ℕ) :
    newton_iteration_sequence P g (a + b) = newton_iteration_sequence P (newton_iteration_sequence P g a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [newton_iteration_sequence, ih]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_iterate_zero_is_zero (P : place_type_measure_minkowski_constructions k F) (n : ℕ) : newton_iteration_sequence P 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (newton_iteration_sequence P 0 n - _) / P.u = 0
    rw [ih, show (0 : F) = algebraMap k F 0 from (map_zero _).symm, valuation_eval_algebra_map_eq_id]
    simp

private theorem valuation_iterate_mul_unit_succ (P : place_type_measure_minkowski_constructions k F) {r : F} (hr : P.1 r ≤ 1) (n : ℕ) :
    newton_iteration_sequence P (r * P.u) (n + 1) = newton_iteration_sequence P r n := by
  have hu := P.valuation_uniformizer_properties
  have hlt : P.1 (r * P.u) < 1 := by
    rw [map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hr) (WithZero.exp_lt_one_iff.2 (by norm_num))
  have h1 : newton_iteration_sequence P (r * P.u) 1 = r := by
    change (r * P.u - algebraMap k F (P.ev (r * P.u))) / P.u = r
    rw [(P.ev_eq_zero_iff_val_lt_one hlt.le).2 hlt, map_zero, sub_zero, mul_div_cancel_right₀ _ hu.2.2]
  rw [add_comm, valuation_iterate_additive_index, h1]

private theorem valuation_iterate_additive (P : place_type_measure_minkowski_constructions k F) {a b : F} (ha : P.1 a ≤ 1) (hb : P.1 b ≤ 1)
    (n : ℕ) : newton_iteration_sequence P (a + b) n = newton_iteration_sequence P a n + newton_iteration_sequence P b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (newton_iteration_sequence P (a + b) n - _) / P.u =
      (newton_iteration_sequence P a n - _) / P.u + (newton_iteration_sequence P b n - _) / P.u
    rw [ih, P.ev_add_tree_pullback_submodule (valuation_iterate_preserves_bound P ha n) (valuation_iterate_preserves_bound P hb n),
      map_add]
    ring

private theorem valuation_iterate_scalar_mul (P : place_type_measure_minkowski_constructions k F) (c : k) {a : F} (ha : P.1 a ≤ 1) (n : ℕ) :
    newton_iteration_sequence P (algebraMap k F c * a) n = algebraMap k F c * newton_iteration_sequence P a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (newton_iteration_sequence P (algebraMap k F c * a) n - _) / P.u =
      algebraMap k F c * ((newton_iteration_sequence P a n - _) / P.u)
    rw [ih, P.ev_mul_valuation_derivation_degree (valuation_unit_bound_valuation_derivation_degree P c) (valuation_iterate_preserves_bound P ha n), valuation_eval_algebra_map_eq_id,
      map_mul]
    ring

private theorem valuation_shift_invariance_char_p_frobenius_coefficients (P : place_type_measure_minkowski_constructions k F) {g : F} {N : ℕ}
    (hg : P.1 (g * P.u ^ (N + 1)) ≤ 1) (j : ℕ) :
    newton_iteration_sequence P (g * P.u ^ (N + j + 1)) (N + j) = newton_iteration_sequence P (g * P.u ^ (N + 1)) N := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hreg : P.1 (g * P.u ^ (N + j + 1)) ≤ 1 := by
      rw [show N + j + 1 = N + 1 + j by omega, pow_add, ← mul_assoc, map_mul, map_pow]
      exact mul_le_one' hg (pow_le_one' (valuation_unit_le_one P) j)
    rw [show g * P.u ^ (N + (j + 1) + 1) = g * P.u ^ (N + j + 1) * P.u by ring,
      show N + (j + 1) = N + j + 1 by omega, valuation_iterate_mul_unit_succ P hreg, ih]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_bound_via (P : place_type_measure_minkowski_constructions k F) (g : F) :
    P.1 (g * P.u ^ ((-P.to_fin_conversion g).toNat + 1)) ≤ 1 := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have hu := P.valuation_uniformizer_properties
  rw [← P.nonneg_int_valuation_when_val_le_one, P.valuation_mul_valuation_padic_decomposition hg (pow_ne_zero _ hu.2.2), ← zpow_natCast, P.valuation_pow_additive_valuation_derivation_degree,
    hu.2.1]
  omega

private theorem valuation_eval_decomposition (P : place_type_measure_minkowski_constructions k F) {g : F} {M : ℕ}
    (hM : P.1 (g * P.u ^ (M + 1)) ≤ 1) :
    hensel_lift_root P g = P.ev (newton_iteration_sequence P (g * P.u ^ (M + 1)) M) := by
  have h0 := valuation_bound_via P g
  change P.ev (newton_iteration_sequence P (g * P.u ^ ((-P.to_fin_conversion g).toNat + 1)) ((-P.to_fin_conversion g).toNat + 1 - 1)) = _
  rw [Nat.add_sub_cancel]
  rcases le_total M (-P.to_fin_conversion g).toNat with h | h
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, valuation_shift_invariance_char_p_frobenius_coefficients P hM j]
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h
    rw [hj, valuation_shift_invariance_char_p_frobenius_coefficients P h0 j]

private theorem valuation_small_g_is_zero (P : place_type_measure_minkowski_constructions k F) {g : F} (hg : P.1 g ≤ 1) :
    hensel_lift_root P g = 0 := by
  have hu := P.valuation_uniformizer_properties
  have hlt : P.1 (g * P.u ^ (0 + 1)) < 1 := by
    rw [zero_add, pow_one, map_mul, hu.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hg) (WithZero.exp_lt_one_iff.2 (by norm_num))
  rw [valuation_eval_decomposition P hlt.le]
  exact (P.ev_eq_zero_iff_val_lt_one hlt.le).2 hlt

theorem residue_map_additive_valuation_trace_derivations {x : F} (_hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) (h h' : F) :
    scaled_hensel_lift_root k x P (h + h') = scaled_hensel_lift_root k x P h + scaled_hensel_lift_root k x P h' := by
  set D := dual_derivation k P.u x
  set M := max (-P.to_fin_conversion (h * D)).toNat (-P.to_fin_conversion (h' * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := by
    have := valuation_bound_via P (h * D)
    rw [show M + 1 = (-P.to_fin_conversion (h * D)).toNat + 1 + (M - (-P.to_fin_conversion (h * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (valuation_unit_le_one P) _)
  have h2 : P.1 (h' * D * P.u ^ (M + 1)) ≤ 1 := by
    have := valuation_bound_via P (h' * D)
    rw [show M + 1 = (-P.to_fin_conversion (h' * D)).toNat + 1 + (M - (-P.to_fin_conversion (h' * D)).toNat) by omega,
      pow_add, ← mul_assoc, map_mul, map_pow]
    exact mul_le_one' this (pow_le_one' (valuation_unit_le_one P) _)
  have e : (h + h') * D * P.u ^ (M + 1) = h * D * P.u ^ (M + 1) + h' * D * P.u ^ (M + 1) := by
    ring
  have h3 : P.1 ((h + h') * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e]
    exact P.1.map_add_le h1 h2
  change hensel_lift_root P ((h + h') * D) = hensel_lift_root P (h * D) + hensel_lift_root P (h' * D)
  rw [valuation_eval_decomposition P h1, valuation_eval_decomposition P h2, valuation_eval_decomposition P h3, e,
    valuation_iterate_additive P h1 h2, P.ev_add_tree_pullback_submodule (valuation_iterate_preserves_bound P h1 M)
      (valuation_iterate_preserves_bound P h2 M)]

theorem residue_map_scalar_compatible {x : F} (_hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) (a : k) (h : F) :
    scaled_hensel_lift_root k x P (algebraMap k F a * h) = a * scaled_hensel_lift_root k x P h := by
  set D := dual_derivation k P.u x
  set M := (-P.to_fin_conversion (h * D)).toNat
  have h1 : P.1 (h * D * P.u ^ (M + 1)) ≤ 1 := valuation_bound_via P (h * D)
  have e : algebraMap k F a * h * D * P.u ^ (M + 1) =
      algebraMap k F a * (h * D * P.u ^ (M + 1)) := by ring
  have h2 : P.1 (algebraMap k F a * h * D * P.u ^ (M + 1)) ≤ 1 := by
    rw [e, map_mul]
    exact mul_le_one' (valuation_unit_bound_valuation_derivation_degree P a) h1
  change hensel_lift_root P (algebraMap k F a * h * D) = a * hensel_lift_root P (h * D)
  rw [valuation_eval_decomposition P h1, valuation_eval_decomposition P h2, e, valuation_iterate_scalar_mul P a h1,
    P.ev_mul_valuation_derivation_degree (valuation_unit_bound_valuation_derivation_degree P a) (valuation_iterate_preserves_bound P h1 M), valuation_eval_algebra_map_eq_id]

theorem residue_map_vanishes_on_small {x : F} (_hx : transcendental_separable_char_p_frobenius_coefficients k x) (P : place_type_measure_minkowski_constructions k F) {h : F}
    (hh : P.1 (h * dual_derivation k P.u x) ≤ 1) : scaled_hensel_lift_root k x P h = 0 := by
  exact valuation_small_g_is_zero P hh

theorem power_of_u (P : place_type_measure_minkowski_constructions k F) (n : ℤ) :
    scaled_hensel_lift_root k P.u P (P.u ^ n) = if n = -1 then 1 else 0 := by
  have hu := P.valuation_uniformizer_properties
  change hensel_lift_root P (P.u ^ n * dual_derivation k P.u P.u) = _
  rw [derivation_at_smooth_point_evaluates_to_one (unit_of_regular_function_is_smooth P), mul_one]
  rcases le_or_gt 0 n with hn | hn
  · have kernel_nonzero : n ≠ -1 := by omega
    simp only [kernel_nonzero, ↓reduceIte]
    apply valuation_small_g_is_zero
    rw [← P.nonneg_int_valuation_when_val_le_one, P.valuation_pow_additive_valuation_derivation_degree,  hu.2.1]
    omega
  rcases eq_or_lt_of_le (show n ≤ -1 by omega) with rfl | hn'
  · have e : P.u ^ (-1 : ℤ) * P.u ^ (0 + 1) = 1 := by
      rw [zero_add, pow_one, zpow_neg_one, inv_mul_cancel₀ hu.2.2]
    simp only [↓reduceIte]
    rw [valuation_eval_decomposition (M := 0) P (by rw [e, map_one]), e]
    change P.ev 1 = 1
    rw [← map_one (algebraMap k F), valuation_eval_algebra_map_eq_id]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 2) := ⟨(-n - 2).toNat, by omega⟩
  have e : P.u ^ (-((m : ℤ) + 2)) * P.u ^ (m + 1 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hu.2.2]
    push_cast
    rw [show -((m : ℤ) + 2) + (m + 1 + 1) = 0 by ring, zpow_zero]
  have kernel_nonzero : -((m : ℤ) + 2) ≠ -1 := by omega
  simp only [kernel_nonzero, ↓reduceIte]
  rw [valuation_eval_decomposition (M := m + 1) P (by rw [e, map_one]), e, add_comm m 1,
    valuation_iterate_additive_index]
  have h1 : newton_iteration_sequence P (1 : F) 1 = 0 := by
    change ((1 : F) - algebraMap k F (P.ev 1)) / P.u = 0
    rw [← map_one (algebraMap k F), valuation_eval_algebra_map_eq_id, sub_self, zero_div]
  rw [h1, valuation_iterate_zero_is_zero, ← map_zero (algebraMap k F), valuation_eval_algebra_map_eq_id]

end multivariate_polynomial_homogeneous.valuation_trace_derivations
