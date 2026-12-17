module
public import Proofs.valuation_frobenius_expansion

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

variable {k L : Type} [Field k] [Field L] [Algebra k L] [IsAlgClosed k] [transcendence_cone_data k L]

theorem transition_unit_inverse {z : L} (hz : transcendental_separable_field_extension_valuation k z) (P : place_type_measure_minkowski_constructions k L) :
    dual_derivation k z P.u * dual_derivation k P.u z = 1 := by
  have h := tangent_vector_chain_rule hz (underlying_element_is_tangent_vector P) z
  rwa [differential_at_tangent_vector_of_unit hz, eq_comm] at h

theorem transition_function_exp_formula {z : L} (hz : transcendental_separable_field_extension_valuation k z) (P : place_type_measure_minkowski_constructions k L) :
    P.1 (dual_derivation k z P.u) = WithZero.exp (finsupp_valuation k z P) := by
  have h := transition_unit_inverse hz P
  have h2 : dual_derivation k P.u z ≠ 0 := right_ne_zero_of_mul_eq_one h
  rw [eq_inv_of_mul_eq_one_left h, map_inv₀, P.v_factors_through_W h2, eq_char_p_frobenius_coefficients hz, valuation_via_derivation, WithZero.exp_neg,
    inv_inv]

theorem transition_function_valuation_bound {z : L} (hz : transcendental_separable_field_extension_valuation k z) {E : valuation_finsupp_type k L} (hE : 0 ≤ E) {f : L} (hf : f ∈ bounded_element_submodule E) :
    dual_derivation k z f ∈ bounded_element_submodule (finsupp_valuation k z + 2 • E) := by
  rw [mem_bounded_iff_valuation_bound]
  intro P
  rw [tangent_vector_chain_rule hz (underlying_element_is_tangent_vector P) f, map_mul, transition_function_exp_formula hz P, Finsupp.add_apply,
    WithZero.exp_add]
  gcongr
  rw [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have h_e_eq_zero : 0 ≤ E P := hE P
  by_cases h1 : P.1 f ≤ 1
  · refine (residue_valuation_le_one P h1).trans ?_
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    omega
  · have rational_in_zmultiples_implies_zero : f ≠ 0 := by
      rintro rfl
      simp at h1
    refine (valuation_shift_bound_char_p_frobenius_coefficients P rational_in_zmultiples_implies_zero).trans (WithZero.exp_le_exp.2 ?_)
    have h2 := (mem_bounded_iff_valuation_lower_bound rational_in_zmultiples_implies_zero).1 hf P
    have h3 : P.to_fin_conversion f < 0 := by
      rw [← not_le, place_type_measure_minkowski_constructions.valuation_le_one_implies_int_val_nonneg]
      exact h1
    omega

theorem transition_function_nonzero_valuation {z : L} (hz : transcendental_separable_field_extension_valuation k z) {P : place_type_measure_minkowski_constructions k L} {f : L} (hf : P.to_fin_conversion f = 1) :
    dual_derivation k z f ≠ 0 ∧ P.to_fin_conversion (dual_derivation k z f) = -finsupp_valuation k z P := by
  have rational_in_zmultiples_implies_zero : f ≠ 0 := by
    rintro rfl
    simp [place_type_measure_minkowski_constructions.to_fin_conversion] at hf
  obtain ⟨kernel_nonzero, add_order_eq_n⟩ := valuation_shift_nonzero_and_val P rational_in_zmultiples_implies_zero (by rw [hf]; simp)
  have hu0 : dual_derivation k z P.u ≠ 0 := left_ne_zero_of_mul_eq_one (transition_unit_inverse hz P)
  rw [tangent_vector_chain_rule hz (underlying_element_is_tangent_vector P) f]
  refine ⟨mul_ne_zero hu0 kernel_nonzero, ?_⟩
  rw [P.height_one_valuation_mul hu0 kernel_nonzero, add_order_eq_n, hf, sub_self, add_zero, place_type_measure_minkowski_constructions.to_fin_conversion, transition_function_exp_formula hz P,
    WithZero.log_exp]

theorem membership_ratio_transition {x z : L} (hx : transcendental_separable_field_extension_valuation k x) (hz : transcendental_separable_field_extension_valuation k z) (n : ℕ) (h : L) :
    h ∈ def_zsmul_submodule k x n ↔ h / dual_derivation k x z ^ n ∈ def_zsmul_submodule k z n := by
  have hw : dual_derivation k x z ≠ 0 := (tangent_vector_iff_differential_nonzero hx).1 hz
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  have hn : (dual_derivation k x z ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hw)
  have hq : h / dual_derivation k x z ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hw)
  have h_forall_k_j : monomial_weight k (h / dual_derivation k x z ^ n) = monomial_weight k h - (n : ℤ) • monomial_weight k (dual_derivation k x z) := by
    rw [div_eq_mul_inv, p_adic_val_times_p_pow_m hh hn, ← zpow_natCast, ← zpow_neg, valuation_pow_valuation_derivation_degree, neg_smul,
      ← sub_eq_add_neg]
  rw [def_zsmul_submodule, def_zsmul_submodule, mem_divisor_module_iff hh, mem_divisor_module_iff hq, additive_char_p_frobenius_coefficients_2 hx hz, h_forall_k_j, smul_add]
  have e : monomial_weight k h - (n : ℤ) • monomial_weight k (dual_derivation k x z) + ((n : ℤ) • finsupp_valuation k x + (n : ℤ) • monomial_weight k (dual_derivation k x z)) =
      monomial_weight k h + (n : ℤ) • finsupp_valuation k x := by abel
  rw [e]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
