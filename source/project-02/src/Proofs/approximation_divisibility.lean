import Proofs.valuation_derivation_data

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace approximation_divisibility_specialization
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}
  {x y : X} {U : ValuationSubring L}

theorem floor_div_unique (h : stalk_eval_at_point q f a) (h' : stalk_eval_at_point q f b) : a = b := by
  obtain ⟨φ, e, -⟩ := (pole_instance.stalk_specialization X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  obtain ⟨_, rfl⟩ := (e _ _).1 h'
  rfl

theorem ex (h : f ∈ stalk_image_subring (derivative_region q)) : ∃ a, stalk_eval_at_point q f a := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨_, s, rfl, rfl⟩

theorem mul (h : stalk_eval_at_point q f a) (h' : stalk_eval_at_point q g b) : stalk_eval_at_point q (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem pow (h : stalk_eval_at_point q f a) (n : ℕ) : stalk_eval_at_point q (f ^ n) (a ^ n) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨s ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem multiset_nil : stalk_eval_at_point q 1 1 := ⟨1, map_one _, map_one _⟩

theorem nonzero_iff (h : stalk_eval_at_point q f a) : a ≠ 0 ↔ regular_and_invertible (derivative_region q) f := by
  obtain ⟨φ, e, u⟩ := (pole_instance.stalk_specialization X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  exact u _

theorem one_inv_x (h : stalk_eval_at_point q f a) (h0 : a ≠ 0) : stalk_eval_at_point q f⁻¹ a⁻¹ := by
  have u := (nonzero_iff h).1 h0
  obtain ⟨b, hb⟩ := ex u.2.2
  have := mul h hb
  rw [mul_inv_cancel₀ u.1] at this
  rwa [← eq_inv_of_mul_eq_one_right (floor_div_unique this multiset_nil)]

theorem le (h : x ⤳ y) : stalk_image_subring y ≤ stalk_image_subring x := (pole_instance.val_ring_axioms X).2.1 y x h

theorem valuation_unit_if_both_le_one (h : x ⤳ y) (u : regular_and_invertible y f) : regular_and_invertible x f := ⟨u.1, le h u.2.1, le h u.2.2⟩

theorem vanishing_at_product (h : regular_and_invertible y f) (h' : regular_and_invertible y g) : regular_and_invertible y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem denominator_inv (h : regular_and_invertible y f) : regular_and_invertible y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem function_field_ratio_divides {c : X → X.functionField} (h : cone_ring_condition c) (s : x ⤳ y) : regular_and_invertible x (c y / c x) :=
  (Filter.Eventually.filter_mono s (h y)).self_of_nhds

theorem function_field_nonzero {c : X → X.functionField} (h : cone_ring_condition c) (y : X) : c y ≠ 0 :=
  fun e => (h y).self_of_nhds.1 (by simp [e])

theorem ring_hom_preserves_one_discriminant_height_main (h : a ≠ 0) (m : a ∈ U) (m' : a⁻¹ ∈ U) : U.valuation a = 1 := by
  have := (U.valuation_le_one_iff _).2 m'
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h))] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 m) this

theorem ring_hom_maps_into_subfield (h : ∃ z ∈ U, stalk_eval_at_point q f z) (v : stalk_eval_at_point q f a) : a ∈ U := by
  obtain ⟨z, m, e⟩ := h
  exact floor_div_unique e v ▸ m

theorem valuation_eq_one_from_data (n : witt_congruence_pair q U y) (u : regular_and_invertible y f) (v : stalk_eval_at_point q f a) : U.valuation a = 1 :=
  have h := (nonzero_iff v).2 (valuation_unit_if_both_le_one n.1 u)
  ring_hom_preserves_one_discriminant_height_main h (ring_hom_maps_into_subfield (n.2 _ u.2.1) v) (ring_hom_maps_into_subfield (n.2 _ u.2.2) (one_inv_x v h))

theorem hom (O : X.Opens) (g : genericPoint X ∈ O) (h : derivative_region q ∈ O) :
    ∃ ρ : Γ(X, O) →+* L, ∀ s, stalk_eval_at_point q (X.presheaf.germ O _ g s) (ρ s) := by
  obtain ⟨ρ, e⟩ := ((pole_instance.quasi_theta_properties_2 X O L).1 q).1 h
  exact ⟨ρ, fun s => ((pole_instance.stalk_specialization X L q).2.1 O g s _ h).2 (((e s).1 _).2 rfl)⟩

theorem f_is_additive : function_range_characterization := opaque_property_implies pole_instance

variable {K : Type} [Field K] [Algebra K L] {Φ : presentation_data_field_extension_valuation} {d : Derivation K L L} (S : derivation_data_structure Φ d)

theorem sequence_term (h : is_fixed U) : ∃ y, witt_congruence_pair S.q U y :=
  pole_instance.bivariate_eval_subalgebra_2 Φ.X (Φ.π ≫ Φ.b) L S.q U fun n => by
    have := h ((n : ℚ)⁻¹)
    rwa [Rat.cast_inv_nat] at this

theorem exists_divisibility_and_unit : ∃ f ∈ stalk_image_subring (derivative_region S.q), ∃ e, Φ.power_condition (Φ.log_of_bounded (derivative_region S.q)) f e ∧ regular_and_invertible (derivative_region S.q) e := by
  obtain ⟨f, m, e, s, u⟩ := S.smooth
  have v := ((f_is_additive Φ.togeometric_setup_structure).2.2 _).2.2 S.off
  refine ⟨f, m, e * Φ.f (derivative_region S.q), s.trans ?_, vanishing_at_product u v⟩
  rw [geometric_setup_structure.log_of_bounded, mul_assoc, mul_div_cancel₀ _ v.1]

variable {S} {γ : Φ.X → L} {y : Φ.X}

theorem size (g : S.specializes_from_closed_point γ) (n : witt_congruence_pair S.q U y) : S.has_nat_size U (γ y) := by
  obtain ⟨T, m, s⟩ := (g y n.1).2.2.2
  exact s U fun f h => n.2 f (m f h)

theorem ratio_mod_p (g : S.specializes_from_closed_point γ) (n : derivative_region S.q ⤳ y) {f e : Φ.K} (s : Φ.power_condition (Φ.log_of_bounded y) f e) (h : stalk_eval_at_point S.q f a)
    (h' : stalk_eval_at_point S.q e b) (U : ValuationSubring L) : U.valuation (d a) = U.valuation b * U.valuation (γ y) := by
  have := congrArg U.valuation ((g y n).2.2.1 f e a b s h h')
  rwa [map_pow, map_pow, pow_left_inj₀ zero_le zero_le Φ.pos.ne', map_mul] at this

end approximation_divisibility_specialization
end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
