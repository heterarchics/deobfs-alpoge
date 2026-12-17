module
public import Proofs.maximal_reduction_bounded_lift
public import Proofs.lift_expression_property
public import Proofs.valuation_shift_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial witt_vector_length_two
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (witt_vector_length_two p k) A] [CharP K p] [IsAlgClosed k] [transcendence_cone_data k K]

private theorem mul_le_mul_left_cancel_linear_recurrence_and_polynomial_bounds {a b c : ℤᵐ⁰} (hc : c ≠ 0)
    (h : c * a ≤ c * b) : a ≤ b := by
  simpa [inv_mul_cancel_left₀ hc] using mul_le_mul_right h c⁻¹

private theorem exp_mul_le_div {a b : ℤᵐ⁰} {n : ℤ} (h : WithZero.exp n * a ≤ b) :
    a ≤ WithZero.exp (-n) * b := by
  calc a = (WithZero.exp n)⁻¹ * (WithZero.exp n * a) :=
        (inv_mul_cancel_left₀ WithZero.exp_ne_zero a).symm
    _ ≤ (WithZero.exp n)⁻¹ * b := mul_le_mul_right h _
    _ = WithZero.exp (-n) * b := by rw [WithZero.exp_neg]

namespace perfect_ring_data
variable {M : perfect_ring_data p k K A} {E : α → A} {P : place_type_measure_minkowski_constructions k K} (hx : transcendental_separable_field_extension_valuation k M.lift_to_extended_index) {φ ψ : M.Lift}
include hx

theorem is_integral_over_adjoin.substitute_bound (hφ : M.is_integral_over_adjoin E P φ)
    (h : P.1 (ψ.digit_value M.coord - φ.digit_value M.coord) ≤ WithZero.exp (-(p * finsupp_valuation k M.lift_to_extended_index P))) :
    M.is_integral_over_adjoin E P ψ := by
  intro b hb a
  have hd := differential_at_tangent_vector_of_unit hx
  have h1 := hφ b hb a
  have hr : P.1 (M.red (E a * Ring.inverse (E b))) ≤ 1 := by
    rw [map_mul, M.red_preserves_ring_inverse, map_mul, map_inv₀]
    have corollary_Q : P.1 (M.red (E b)) ≠ 0 := (Valuation.ne_zero_iff _).2 hb.1
    calc P.1 (M.red (E a)) * (P.1 (M.red (E b)))⁻¹ ≤ P.1 (M.red (E b)) * (P.1 (M.red (E b)))⁻¹ :=
          mul_le_mul_left (hb.2 a) _
      _ = 1 := mul_inv_cancel₀ corollary_Q
  have hD := valuation_bound_transformed hx P hr
  have hsub := M.lift_difference_formula hd φ ψ (E a * Ring.inverse (E b))
  rw [sub_eq_iff_eq_add'] at hsub
  rw [hsub]
  refine Valuation.map_add_le _ h1 ?_
  rw [map_mul, map_pow]
  calc _ ≤ WithZero.exp (finsupp_valuation k M.lift_to_extended_index P) ^ p * WithZero.exp (-(p * finsupp_valuation k M.lift_to_extended_index P)) :=
        mul_le_mul' (pow_le_pow_left' hD p) h
    _ = 1 := by rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]

theorem is_integral_over_adjoin.height_bound_sub (hc : M.exponential_value_achieved E P) (hφ : M.is_integral_over_adjoin E P φ) (hψ : M.is_integral_over_adjoin E P ψ) :
    P.1 (ψ.digit_value M.coord - φ.digit_value M.coord) ≤ WithZero.exp (-(p * finsupp_valuation k M.lift_to_extended_index P)) := by
  obtain ⟨z, hz, det_nonzero_2⟩ := hc
  have hd := differential_at_tangent_vector_of_unit hx
  have h1 := ((valuation_unit_ball_membership.1 hz) φ hφ).2
  have h2 := ((valuation_unit_ball_membership.1 hz) ψ hψ).2
  have hle : P.1 (ψ.digit_value z - φ.digit_value z) ≤ 1 := Valuation.map_sub_le _ h2 h1
  rw [M.lift_difference_formula hd φ ψ z, map_mul, map_pow, det_nonzero_2, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  exact (exp_mul_le_div hle).trans_eq (mul_one _)

theorem is_integral_over_adjoin.zero_at_element (hφ : M.is_integral_over_adjoin E P φ) {u : A} (hu : dual_derivation k M.lift_to_extended_index (M.red u) ≠ 0)
    (h : P.1 (φ.digit_value u) ≤ P.1 (dual_derivation k M.lift_to_extended_index (M.red u)) ^ p * WithZero.exp (-(p * finsupp_valuation k M.lift_to_extended_index P)))
    (hψ : ψ.digit_value u = 0) : M.is_integral_over_adjoin E P ψ := by
  refine is_integral_over_adjoin.substitute_bound hx hφ ?_
  have hd := differential_at_tangent_vector_of_unit hx
  have hsub := M.lift_difference_formula hd ψ φ u
  rw [hψ, sub_zero] at hsub
  rw [hsub, map_mul, map_pow] at h
  have hD : P.1 (dual_derivation k M.lift_to_extended_index (M.red u)) ^ p ≠ 0 := pow_ne_zero _ ((Valuation.ne_zero_iff _).2 hu)
  rw [Valuation.map_sub_swap]
  exact mul_le_mul_left_cancel_linear_recurrence_and_polynomial_bounds hD h

theorem is_integral_over_adjoin.zero_at_max_element (hφ : M.is_integral_over_adjoin E P φ) {u : A} (hu : u ∈ M.bounded_lift_subalgebra E P)
    (h : P.1 (dual_derivation k M.lift_to_extended_index (M.red u)) = WithZero.exp (finsupp_valuation k M.lift_to_extended_index P)) (hψ : ψ.digit_value u = 0) :
    M.is_integral_over_adjoin E P ψ := by
  refine is_integral_over_adjoin.zero_at_element hx hφ ?_ ?_ hψ
  · intro h0
    rw [h0, map_zero] at h
    exact WithZero.exp_ne_zero h.symm
  · rw [h, ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul, add_neg_cancel, WithZero.exp_zero]
    exact ((valuation_unit_ball_membership.1 hu) φ hφ).2

theorem is_integral_over_adjoin.bound_via_eta (hc : M.exponential_value_achieved E P) (hφ : M.is_integral_over_adjoin E P φ) :
    P.1 (M.lift_to_extended_index ^ (p - 1) + dual_derivation k M.lift_to_extended_index (φ.digit_value M.coord)) ≤
      WithZero.exp ((1 - (p : ℤ)) * finsupp_valuation k M.lift_to_extended_index P) := by
  obtain ⟨z, hz, det_nonzero_2⟩ := hc
  have hd := differential_at_tangent_vector_of_unit hx
  obtain ⟨norm_nonneg_z, coordinate_satisfies_H⟩ := (valuation_unit_ball_membership.1 hz) φ hφ
  have hle : P.1 (M.red z ^ (p - 1) * dual_derivation k M.lift_to_extended_index (M.red z) + dual_derivation k M.lift_to_extended_index (φ.digit_value z)) ≤
      WithZero.exp (finsupp_valuation k M.lift_to_extended_index P) := by
    refine Valuation.map_add_le _ ?_ (valuation_bound_transformed hx P coordinate_satisfies_H)
    rw [map_mul, map_pow, det_nonzero_2]
    exact mul_le_of_le_one_left' (pow_le_one' norm_nonneg_z _)
  rw [M.S_squared_formula _ hd φ z, map_mul, map_pow, det_nonzero_2, ← WithZero.exp_nsmul, nsmul_eq_mul] at hle
  refine (exp_mul_le_div hle).trans_eq ?_
  rw [← WithZero.exp_add]
  congr 1
  ring

end perfect_ring_data
end bounded_height_framework.linear_recurrence_and_polynomial_bounds
