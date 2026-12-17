import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry derivation_interpolation_data geometric_setup_field_extension_valuation Filter

namespace opaque_property_implies
variable {X : Scheme.{0}} [IsIntegral X] {y : X} {f g : X.functionField}

theorem property_closed_under_division (h : regular_and_invertible y f) (h' : regular_and_invertible y g) : regular_and_invertible y (f / g) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem mul (h : regular_and_invertible y f) (h' : regular_and_invertible y g) : regular_and_invertible y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

end opaque_property_implies
open opaque_property_implies

theorem opaque_property_implies : axioms_imply_function_range_characterization := by
  intro b Φ
  have l := b.val_ring_axioms Φ.X
  have co : cone_ring_condition Φ.f := fun y => by
    obtain ⟨U, h, a, m, -, u⟩ := Φ.eqn_poly y
    filter_upwards [U.1.2.mem_nhds m, (l.1 _).2.1.mem_nhds (u y m)] with z hz e
    have := property_closed_under_division (u z hz) e
    rwa [div_div_div_cancel_left' _ _ (div_ne_zero_iff.1 (u y m).1).1] at this
  refine ⟨co, fun y => ?_, fun y => ?_⟩
  · filter_upwards [co y, (b.sieve_main_bounds_3 Φ.togeometric_setup_field_extension_valuation y).2.1] with z e e'
    have := property_closed_under_division e' e
    rwa [div_div_div_comm] at this
  obtain ⟨U, h, a, m, k, u⟩ := Φ.eqn_poly y
  obtain ⟨n, n'⟩ := div_ne_zero_iff.1 (u y m).1
  obtain ⟨r, r'⟩ := l.2.2 U h a y m
  refine ⟨?_, ?_⟩
  · have := mul_mem r (u y m).2.2
    rwa [← div_eq_mul_inv, div_div_cancel₀ n] at this
  · have s : y ∈ Set.range Φ.z ↔ y ∉ Φ.X.basicOpen a := by
      rw [← Φ.z.isClosedEmbedding.isClosed_range.closure_eq, ← Φ.z.support_ker, SetLike.mem_coe,
        Scheme.IdealSheafData.mem_support_iff_of_mem m, k, Scheme.zeroLocus_span, Scheme.zeroLocus_singleton]
      rfl
    rw [s, not_not, ← r']
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := mul (u y m) e
      rwa [div_mul_cancel₀ _ n'] at this
    · have := property_closed_under_division e (u y m)
      rwa [div_div_cancel₀ n] at this

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
