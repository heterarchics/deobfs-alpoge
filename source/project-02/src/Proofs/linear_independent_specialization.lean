import Proofs.valuation_derivation_data
import Proofs.ultraproduct_reduction_compat

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data

namespace existence_decomposition_outside_range
open ultraproduct_reduction_compatibility

theorem build_frame {Φ : presentation_data_field_extension_valuation} {y : Φ.X} (h : Φ.slope_condition y) (h' : y ∉ Set.range Φ.z) : ∃ u f g : Φ.K,
    D (Base Φ.π) Φ.K f = g • Φ.θ ∧ f ∈ stalk_image_subring y ∧ base_change_fiber_data y Φ.s u ∧ base_change_fiber_data y Φ.r (u * g ^ Φ.k) := by
  obtain ⟨f, m, e, s, neg_units_bounded⟩ := h
  obtain ⟨u, u1, primrec_snd_unpair, j, witt_vector_generator_root_height_bounds_3_2⟩ := Φ.presentation y
  have monic_polynomial_eval := ((opaque_property_implies pole_instance Φ.togeometric_setup_structure).2.2 _).2.2 h'
  have un := mul_closed_ultraproduct_reduction_compatibility neg_units_bounded monic_polynomial_eval
  have up : regular_and_invertible y ((e * Φ.f y) ^ Φ.k) :=
    ⟨pow_ne_zero _ un.1, pow_mem un.2.1 _, inv_pow (e * Φ.f y) Φ.k ▸ pow_mem un.2.2 _⟩
  have eq : ∀ j, u * (e * Φ.c y) ^ Φ.k * Φ.r j = (e * Φ.f y) ^ Φ.k * (u * Φ.log_of_bounded y ^ Φ.k * Φ.r j) := fun j => by
    have := monic_polynomial_eval.1
    simp only [geometric_setup_structure.log_of_bounded, mul_pow, div_pow]
    field_simp
  exact ⟨u, f, _, s, m, u1, fun j => eq j ▸ mul_mem up.2.1 (primrec_snd_unpair j), j, eq j ▸ mul_closed_ultraproduct_reduction_compatibility up witt_vector_generator_root_height_bounds_3_2⟩

end existence_decomposition_outside_range

open ultraproduct_reduction_compatibility in
theorem level6_prop_implies_linear_independent_specialization (_ : level6_prop_structure) : dual_extension_main_theorem := by
  intro K Ω _ _ _ _ Φ δ S L d μ frame_derivative_formula hd
  obtain ⟨poly_range_in_domain, fa⟩ := sub_namespace_modular_form_theorem pole_instance L Ω (algebraMap L Ω)
  obtain ⟨q, hq⟩ := fa _ S.q fun w v => ⟨⟨w, frame_derivative_formula v⟩, rfl⟩
  obtain ⟨un, twisted_sum_map⟩ := (pole_instance.stalk_specialization _ _ q).2.2 Ω (algebraMap L Ω)
  rw [hq] at un twisted_sum_map
  have up : ∀ {f z}, stalk_eval_at_point q f z → stalk_eval_at_point S.q f z := fun v => (twisted_sum_map _ _).2 ⟨_, v, rfl⟩
  obtain ⟨u, f, g, s, m, ⟨a1, i, a2⟩, exponential_size_bound, j, product_le_exponential⟩ := existence_decomposition_outside_range.build_frame (un ▸ S.smooth) (un ▸ S.off)
  choose a ha using fun i => ex (a1 i)
  choose b hb using fun i => ex (exponential_size_bound i)
  obtain ⟨x, hx⟩ := ex m
  have a0 : (a i : Ω) ≠ 0 := by simpa using (nonzero_iff (ha i)).2 a2
  have index_three : (b j : Ω) ≠ 0 := by simpa using (nonzero_iff (hb j)).2 product_le_exponential
  have cr := fun i j => S.cross u f g _ _ _ i j s (up hx) (up (ha i)) (up (hb j))
  have eA : ∀ i, S.A i = μ ^ Φ.k * (S.B j / b j) * ((d x ^ Φ.k * a i : L) : Ω) := fun i => by
    have := cr i j
    rw [hd, mul_pow] at this
    push_cast
    field_simp
    linear_combination this
  obtain ⟨i', hi⟩ := Function.ne_iff.1 S.a_ne_zero
  rw [eA] at hi
  obtain ⟨⟨m0, n0⟩, x0⟩ := (mul_ne_zero_iff.1 hi).imp_left mul_ne_zero_iff.1
  have eB : ∀ j', S.B j' = S.B j / b j * b j' := fun j' => by
    have := cr i j'
    rw [eA, hd, mul_pow] at this
    push_cast at this x0
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m0 (left_ne_zero_of_mul x0)) a0) ?_
    linear_combination -this
  refine ⟨⟨q, S.p, fun i => d x ^ Φ.k * a i, b, (cancel_epi (spec (algebraMap L Ω))).1 ?_, un ▸ S.smooth, un ▸ S.off,
    fun z => x0 (congrArg Subtype.val (congrFun z i')), fun z => index_three (congrArg Subtype.val (congrFun z j)), ?_⟩, _, n0,
    eA, eB⟩
  · rw [← Category.assoc, hq, S.base, ← Category.assoc _ (spec _), ← Spec.map_comp]
    rfl
  · intro u f g f' a' b' i₁ j₁ s v1 v2 v3
    have := S.cross u f g _ _ _ i₁ j₁ s (up v1) (up v2) (up v3)
    rw [eA, eB j₁, hd, mul_pow] at this
    refine Subtype.ext (mul_left_cancel₀ (mul_ne_zero m0 n0) ?_)
    push_cast at this ⊢
    linear_combination this

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
