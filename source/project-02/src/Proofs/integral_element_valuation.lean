import Proofs.adic_height_growth_bound
import Proofs.transcendental_place_correspondence

noncomputable section
namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries

def integral_element_at_point {X : Scheme.{0}} [IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

variable {F : Type} [Field F]

def smooth_proper_model_condition (C : smooth_proper_integral_curve F) (T : Set C.X) (O : ValuationSubring F) : Prop := ∃ (𝒳 Z : Scheme.{0})
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧ Etale (z ≫ t) ∧
      i ⁻¹' Set.range z = T

variable (F) in
structure Pair : Type 1 where
  C : smooth_proper_integral_curve F
  x : C.pointed_stalk_hom
  Δ : Finset C.X
  closed : ∀ y ∈ Δ, IsClosed {y}
  off : x.sequence_term ∉ Δ

namespace Pair
variable (P : Pair F)

def frame_degree : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y

def exists_good_base_change (O : ValuationSubring F) : Prop := P.C.smooth_proper_model_condition (insert P.x.sequence_term P.Δ) O

def ideal_membership_via_integrality (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (valuation_adjoin_subalgebra j)) : Prop :=
  ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, integral_element_at_point y f)

def monic_polynomial_divisibility_characterization (u : P.C.field) (f : F[X]) : Prop := F⟮u⟯ = ⊤ ∧ u ∉ stalk_image_subring P.x.sequence_term ∧ f.Monic ∧
  ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, integral_element_at_point y (aeval u p)

end Pair

def is_homogeneous_value {C : smooth_proper_integral_curve F} (j : C.field →ₐ[F] F⸨X⸩) (y : C.pointed_stalk_hom) (χ : valuation_adjoin_subalgebra j →ₐ[F] F) : Prop :=
  ∀ f (a : valuation_adjoin_subalgebra j), j f = a.1 → integral_element_at_point y.sequence_term (f - algebraMap F _ (χ a))

def pair_existence_statement : Prop := ∀ (F : Type) [Field F] [PerfectField F] (P : Pair F) j, place_order_condition P.x j →
  smooth_subalgebra_with_pole_count P.C.genus_2 (valuation_adjoin_subalgebra j) ∧
    ∃ I, P.ideal_membership_via_integrality j I ∧ I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (valuation_adjoin_subalgebra j ⧸ I) = P.frame_degree

def pair_construction_statement : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) j
  (I : Ideal (valuation_adjoin_subalgebra j)), place_order_condition x j → I ≠ ⊥ → I.IsRadical → ∃ Δ h h', (Pair.mk C x Δ h h').ideal_membership_via_integrality j I

def prime_approximation_evaluation : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) j, place_order_condition x j →
  ∃ e : {y : C.pointed_stalk_hom // y ≠ x} ≃ (valuation_adjoin_subalgebra j →ₐ[F] F), ∀ y χ, is_homogeneous_value j y.1 χ ↔ χ = e y

def separable_polynomial_pair_statement : Prop := ∀ (F : Type) [Field F] [PerfectField F], (∀ P : Pair F, (P.C.genus_2 = 0 ↔ ∃ u f,
  P.monic_polynomial_divisibility_characterization u f) ∧ ∀ u f, P.monic_polynomial_divisibility_characterization u f → f.Separable ∧ f.natDegree = P.frame_degree) ∧
    ∀ f : F[X], f.Monic → f.Separable → ∃ (P : Pair F) (u : P.C.field), P.monic_polynomial_divisibility_characterization u f

def valuation_ring_pair_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (∀ j I, 0 < P.C.genus_2 → place_order_condition P.x j → P.ideal_membership_via_integrality j I →
    (P.exists_good_base_change O ↔ smooth_formally_unramified_subalgebra P.C.genus_2 I w.1)) ∧ ∀ u f, P.monic_polynomial_divisibility_characterization u f → (P.exists_good_base_change O ↔ valuation_derivative_bound_linear_recurrence_and_polynomial_bounds f w)

def p_adic_lift_statement : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom)
  (w : FinitePlace F) (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (C.has_smooth_proper_model O ↔ C.smooth_proper_model_condition {x.sequence_term} O) ∧
      ∀ j, 0 < C.genus_2 → place_order_condition x j → (C.has_smooth_proper_model O ↔ height_bounds_product_formula C.genus_2 (valuation_adjoin_subalgebra j) w.1)

def resolution_approximation_system : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F)
  (I : Ideal A) (w : FinitePlace F), Function.Injective χ → (∀ a, a ∈ I ↔ ∀ i, χ i a = 0) →
    (smooth_formally_unramified_subalgebra g I w.1 ↔ good_reduction_property g χ w.1)

end bounded_height_framework.smooth_proper_integral_curve
