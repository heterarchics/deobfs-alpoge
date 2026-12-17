import Proofs.valuation_derivation_data

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace valuation_scaling_congruence
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem mul (h : stalk_eval_at_point q f a) (h' : stalk_eval_at_point q g b) : stalk_eval_at_point q (f * g) (a * b) := valuation_multiplicative_scheme_function_field_main_construction q h h'

theorem pow (h : stalk_eval_at_point q f a) (m : ℕ) : stalk_eval_at_point q (f ^ m) (a ^ m) := valuation_power_scheme_function_field_main_construction q h m

theorem one_inv_x (h : stalk_eval_at_point q f a) (h' : a ≠ 0) : stalk_eval_at_point q f⁻¹ a⁻¹ := valuation_inverse_scheme_function_field_main_construction q pole_instance.stalk_specialization h h'

theorem unique_2 (h : stalk_eval_at_point q f a) (h' : stalk_eval_at_point q g b) (e : f = g) : a = b :=
  valuation_unique_scheme_function_field_main_construction q pole_instance.stalk_specialization h (e ▸ h')

theorem mem_3 (h : stalk_eval_at_point q f a) : f ∈ stalk_image_subring (derivative_region q) := valuation_implies_regularity q h

theorem ex (h : f ∈ stalk_image_subring (derivative_region q)) : ∃ a, stalk_eval_at_point q f a := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨_, a, rfl, rfl⟩

theorem nonzero_iff (h : stalk_eval_at_point q f a) : a ≠ 0 ↔ regular_and_invertible (derivative_region q) f := by
  obtain ⟨φ, hφ, phi_bound⟩ := (pole_instance.stalk_specialization X L q).1
  obtain ⟨m, rfl⟩ := (hφ _ _).1 h
  exact phi_bound _

theorem build_frame {n : ℕ} {s : Fin n → X.functionField} {u : X.functionField} (h : base_change_fiber_data (derivative_region q) s u) :
    ∃ a : Fin n → L, (∀ i, stalk_eval_at_point q (u * s i) (a i)) ∧ ∃ i, a i ≠ 0 := by
  choose a ha using fun i => ex (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨a, ha, i, (nonzero_iff (ha i)).2 hi⟩

end valuation_scaling_congruence
end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
