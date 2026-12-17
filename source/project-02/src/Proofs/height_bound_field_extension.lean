import Proofs.transcendental_place_correspondence

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 Module NumberField IsDedekindDomain
open scoped LaurentSeries

def height_bound_property_field_extension_valuation (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) (j : C.field →ₐ[F] F⸨X⸩) (S : Finset (HeightOneSpectrum (𝓞 F))),
  finrank ℚ F ≤ r → C.genus_2 = g → place_order_condition x j → C.good_outside_finset S → ∀ m : ℕ, 0 < m →
    height_bound_for_derivative_data m (cast_succ_2 (valuation_adjoin_subalgebra j) E) (m * finrank F E *
      (a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B))

def adelic_transcendence_setup : Prop := (∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ height_bound_property_field_extension_valuation (2 * n + 1 - n.gcd 4) 1 a b B) ∧
  ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ height_bound_property_field_extension_valuation g r a b B

end bounded_height_framework.smooth_proper_integral_curve
