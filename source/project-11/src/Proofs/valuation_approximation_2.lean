import Proofs.valuation_residue_zero

section

noncomputable section

open valuation_derivation_degree.V IntermediateField
open scoped WithZero

namespace multivariate_polynomial_homogeneous.valuation_trace_derivations

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [transcendental_extension_class_valuation_derivation_degree k F]

omit [IsAlgClosed k] [transcendental_extension_class_valuation_derivation_degree k F] in
private theorem valuation_of_uniformizer_power (P : place_type_measure_minkowski_constructions k F) (m : ℤ) :
    P.1 (P.u ^ m) = WithZero.exp (-m) := by
  rw [map_zpow₀, P.valuation_uniformizer_properties.1, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg, mul_one]

private theorem valuation_bound_below_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1) := by
  refine (WithZero.lt_mul_exp_iff_le (WithZero.exp_ne_zero)).1 ?_
  rwa [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero]

private theorem valuation_truncation_correction (P : place_type_measure_minkowski_constructions k F) {M : ℕ} (hk : ((M - 1 : ℕ) : k) ≠ 0) (hM : 1 ≤ M)
    (a : k) :
    dual_derivation k P.u (algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ))) =
      algebraMap k F a * P.u ^ (-(M : ℤ)) := by
  have kernel_nonzero : ((1 - (M : ℤ) : ℤ) : k) ≠ 0 := by
    have e : ((1 - (M : ℤ) : ℤ) : k) = -((M - 1 : ℕ) : k) := by
      rw [Nat.cast_sub hM]
      push_cast
      ring
    rw [e]
    exact neg_ne_zero.2 hk
  rw [← Algebra.smul_def, Derivation.map_smul, Derivation.leibniz_zpow,
    derivation_at_smooth_point_evaluates_to_one (unit_of_regular_function_is_smooth P), smul_eq_mul, mul_one, zsmul_eq_mul, Algebra.smul_def,
    ← map_intCast (algebraMap k F), ← mul_assoc, ← map_mul, div_mul_cancel₀ _ kernel_nonzero]
  congr 2
  ring

private theorem valuation_approximation_step (P : place_type_measure_minkowski_constructions k F) {M : ℕ} (hM : 2 ≤ M)
    (hk : ((M - 1 : ℕ) : k) ≠ 0) {φ G : F} (hφ : P.1 φ ≤ WithZero.exp (M : ℤ))
    (hG : P.1 (G - algebraMap k F (P.ev (φ * P.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      P.u ^ (1 - (M : ℤ))) = WithZero.exp ((M : ℤ) - 2)) :
    P.1 (φ - dual_derivation k P.u G) ≤ WithZero.exp ((M : ℤ) - 1) := by
  set a := P.ev (φ * P.u ^ M) with ha
  set T := algebraMap k F (a / ((1 - (M : ℤ) : ℤ) : k)) * P.u ^ (1 - (M : ℤ)) with hT
  have hu0 : P.u ≠ 0 := P.valuation_uniformizer_properties.2.2
  have hreg : P.1 (φ * P.u ^ M) ≤ 1 := by
    rw [map_mul, ← zpow_natCast, valuation_of_uniformizer_power]
    calc P.1 φ * WithZero.exp (-(M : ℤ)) ≤ WithZero.exp (M : ℤ) * WithZero.exp (-(M : ℤ)) :=
          mul_le_mul_left hφ _
      _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
  have hsplit : φ - dual_derivation k P.u G =
      (φ * P.u ^ M - algebraMap k F a) * P.u ^ (-(M : ℤ)) - dual_derivation k P.u (G - T) := by
    rw [map_sub, hT, valuation_truncation_correction P hk (by omega) a, sub_mul, mul_assoc, zpow_neg,
      ← zpow_natCast, mul_inv_cancel₀ (zpow_ne_zero _ hu0)]
    ring
  rw [hsplit]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, valuation_of_uniformizer_power, neg_neg]
    calc P.1 (φ * P.u ^ M - algebraMap k F a) * WithZero.exp (M : ℤ)
        ≤ WithZero.exp (-1) * WithZero.exp (M : ℤ) :=
          mul_le_mul_left (valuation_bound_below_one (P.valuation_sub_algebra_map_lt_one hreg)) _
      _ = WithZero.exp ((M : ℤ) - 1) := by rw [← WithZero.exp_add, neg_add_eq_sub]
  · have kernel_nonzero : G - T ≠ 0 := fun e => by
      rw [e, map_zero] at hG
      exact WithZero.exp_ne_zero hG.symm
    have add_order_eq_n : P.to_fin_conversion (G - T) = 2 - (M : ℤ) := by
      rw [place_type_measure_minkowski_constructions.to_fin_conversion, hG, WithZero.log_exp]
      ring
    refine (valuation_shift_bound_char_p_frobenius_coefficients P kernel_nonzero).trans (WithZero.exp_le_exp.2 ?_)
    rw [add_order_eq_n]
    omega

theorem simultaneous_valuation_approximation_char_p_frobenius_coefficients {w : F} (hw : transcendental_separable_char_p_frobenius_coefficients k w) (S : Finset (place_type_measure_minkowski_constructions k F)) {M : ℕ}
    (hM : 2 ≤ M) (hk : ((M - 1 : ℕ) : k) ≠ 0) {h : F}
    (hh : ∀ Q ∈ S, Q.1 (h * dual_derivation k Q.u w) ≤ WithZero.exp (M : ℤ)) :
    ∃ G : F, ∀ Q ∈ S, Q.1 ((h - dual_derivation k w G) * dual_derivation k Q.u w) ≤ WithZero.exp ((M : ℤ) - 1) := by
  obtain ⟨G, hG⟩ := approx S
    (fun Q => algebraMap k F (Q.ev (h * dual_derivation k Q.u w * Q.u ^ M) / ((1 - (M : ℤ) : ℤ) : k)) *
      Q.u ^ (1 - (M : ℤ))) fun _ => (M : ℤ) - 2
  refine ⟨G, fun Q hQ => ?_⟩
  rw [sub_mul, mul_comm (dual_derivation k w G), ← derivation_chain_rule_valuation_trace_derivations (unit_of_regular_function_is_smooth Q) hw G]
  exact valuation_approximation_step Q hM hk (hh Q hQ) (hG Q hQ)

end multivariate_polynomial_homogeneous.valuation_trace_derivations
