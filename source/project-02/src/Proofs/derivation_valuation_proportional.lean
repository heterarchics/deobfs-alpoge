import Proofs.congruence_ring_hom

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open smooth_proper_integral_curve smooth_proper_integral_curve.derivation_interpolation_data smooth_proper_integral_curve.extended_curve_data
open valuation_scaling_congruence

namespace proportional_tuple_valuation

theorem distance_is_little_o {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] {C : smooth_proper_integral_curve K} (i : C.X ⟶ X) (x : C.pointed_stalk_hom)
    {O : ValuationSubring C.field} (hO : O.toSubring = stalk_image_subring x.sequence_term) {n' : ℕ} {s : Fin n' → X.functionField}
    {a : Fin n' → K} {A A₀ : Fin n' → C.field} (ha : nonvanishing_at_points (x.1 ≫ i) s a) (h₀ : nonvanishing_at_points (generic_point_to_integral_scheme C.X ≫ i) s A₀)
    (c : C.field) (hc : ∀ j, A₀ j = c * A j) : reduction_data_structure_perturbed_var_map_bounds O A a := by
  obtain ⟨a0, u, hu⟩ := ha
  have ex : ∀ j, ∃ α : C.field, stalk_eval_at_point (generic_point_to_integral_scheme C.X ≫ i) (u * s j) α ∧ stalk_eval_at_point x.1 α (a j) := fun j => by
    have e : derivative_region (x.1 ≫ i) = i x.sequence_term := Scheme.Hom.comp_apply _ _ _
    have m : u * s j ∈ stalk_image_subring (i x.sequence_term) := e ▸ mem_3 (q := x.1 ≫ i) (hu j)
    obtain ⟨α, h1, -, -, h2⟩ := (pole_instance.iterative_approx_estimates C.X X i).2 x.sequence_term _ m
    exact ⟨α, h1, (h2 K x.1 _ rfl).1 (hu j)⟩
  choose α hα frame_derivative_formula using ex
  obtain ⟨j₀, hj⟩ := Function.ne_iff.1 a0
  have n : α j₀ ≠ 0 := ((nonzero_iff (frame_derivative_formula j₀)).1 hj).1
  obtain ⟨l, hl⟩ := (pole_instance.point_eval_uniqueness X C.field n' _ s).2 A₀ α h₀ ⟨Function.ne_iff.2 ⟨j₀, n⟩, u, hα⟩
  refine ⟨a0, l.1 * c, fun j => ?_⟩
  have e : l.1 * c * A j = α j := by rw [hl, mul_assoc, ← hc, Pi.smul_apply, Units.smul_def, smul_eq_mul]
  rw [e]
  exact ((pole_instance.chi_norm_sq_vanishes K C _ O hO).1 _).1 (((pole_instance.curve_over_field_axiom_2 K C).2.2 x _ _).1 (frame_derivative_formula j))

theorem iterated_power {K L : Type} [Field K] [Field L] [Algebra K L] {Φ : presentation_data_field_extension_valuation} {d : Derivation K L L} (S : derivation_data_structure Φ d) :
    (∃ A₀ c, nonvanishing_at_points S.q Φ.s A₀ ∧ ∀ i, A₀ i = c * S.A i) ∧ ∃ B₀ c, nonvanishing_at_points S.q Φ.r B₀ ∧ ∀ j, B₀ j = c * S.B j := by
  obtain ⟨f, hf, e, he, exists_derivative_operator⟩ := S.smooth
  obtain ⟨u, hs, hr⟩ := Φ.presentation (derivative_region S.q)
  obtain ⟨α, hα, i₀, hi⟩ := build_frame hs
  obtain ⟨β, hβ, j₀, hj⟩ := build_frame hr
  obtain ⟨f', hf'⟩ := ex hf
  obtain ⟨e', coroot_commutes_with_other_e⟩ := ex exists_derivative_operator.2.1
  have unit_determinant_in_group := ((opaque_property_implies pole_instance Φ.togeometric_setup_structure).2.2 _).2.2 S.off
  obtain ⟨g', hg'⟩ := ex unit_determinant_in_group.2.1
  have e0 := (nonzero_iff coroot_commutes_with_other_e).2 exists_derivative_operator
  have g_at_base := (nonzero_iff hg').2 unit_determinant_in_group
  have key : ∀ i j, S.A i * ((e' * g') ^ Φ.k * β j) = d f' ^ Φ.k * α i * S.B j := fun i j => by
    refine S.cross u f _ f' _ _ i j he hf' (hα i) ?_
    convert mul (pow (mul coroot_commutes_with_other_e hg') Φ.k) (hβ j) using 1
    have := unit_determinant_in_group.1
    simp only [geometric_setup_structure.log_of_bounded, mul_pow, div_pow]
    field_simp
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.1 S.a_ne_zero
  replace hi₁ : S.A i₁ ≠ 0 := hi₁
  have n : d f' ^ Φ.k * α i₁ * S.B j₀ ≠ 0 :=
    key i₁ j₀ ▸ mul_ne_zero hi₁ (mul_ne_zero (pow_ne_zero _ (mul_ne_zero e0 g_at_base)) hj)
  have n1 := left_ne_zero_of_mul (left_ne_zero_of_mul n)
  have shift_two_2 := right_ne_zero_of_mul n
  refine ⟨⟨α, (e' * g') ^ Φ.k * β j₀ / (d f' ^ Φ.k * S.B j₀), ⟨Function.ne_iff.2 ⟨i₀, hi⟩, u, hα⟩, fun i => ?_⟩,
    β, d f' ^ Φ.k * α i₁ / (S.A i₁ * (e' * g') ^ Φ.k), ⟨Function.ne_iff.2 ⟨j₀, hj⟩, _, hβ⟩, fun j => ?_⟩
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n1 shift_two_2)]
    linear_combination (key i j₀).symm
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hi₁ (pow_ne_zero _ (mul_ne_zero e0 g_at_base)))]
    linear_combination key i₁ j

end proportional_tuple_valuation
open proportional_tuple_valuation

theorem level11_implies_coefficient_conditions (_h : level11_prop_structure) : derivation_structure_coefficient_conditions := by
  intro Φ K _ _ φ x d S O a b hq hO ha hb
  obtain ⟨⟨A₀, c, h1, h2⟩, B₀, c', h3, h4⟩ := iterated_power S
  rw [hq] at h1 h3
  exact ⟨distance_is_little_o φ.i x hO ha h1 c h2, distance_is_little_o φ.i x hO hb h3 c' h4⟩

end bounded_height_framework.filter_structure_shift_lift_convexity.ultraproduct_valuation_hierarchy
