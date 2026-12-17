import Mathlib

noncomputable section
namespace bounded_height_framework
open CategoryTheory AlgebraicGeometry Module

def smooth_proper_integral_curve.kaehler_submodule_span_bounded_height_framework (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def smooth_proper_integral_curve.section_ring_hom {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def smooth_proper_integral_curve.stalk_image_subring {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

def smooth_proper_integral_curve.degree_submodule {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) : Set X.functionField :=
  {f | ∃ (h : genericPoint X ∈ U) (a : Γ(X, U)), X.presheaf.germ U _ h a = f}

structure smooth_proper_integral_curve (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace smooth_proper_integral_curve
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : smooth_proper_integral_curve F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (section_ring_hom C.hom).toAlgebra

def triple_from_pair : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, kaehler_submodule_span_bounded_height_framework F (stalk_image_subring x)

def genus_2 : ℕ := finrank F C.triple_from_pair

def pointed_stalk_hom : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

def pointed_stalk_hom.sequence_term {C : smooth_proper_integral_curve F} (x : C.pointed_stalk_hom) : C.X := x.1 (IsLocalRing.closedPoint F)

def has_smooth_proper_model (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

def is_isomorphic (C' : smooth_proper_integral_curve F) : Prop := ∃ e : C.X ≅ C'.X, e.hom ≫ C'.hom = C.hom

def section_space_on_open (U : C.X.Opens) : Submodule F C.field := Submodule.span F (degree_submodule U)

def degree_d_covering (U V : C.X.Opens) : Prop := IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤

abbrev hahn_series_homogeneous (U V : C.X.Opens) : Type :=
  C.section_space_on_open (U ⊓ V) ⧸ (C.section_space_on_open U ⊔ C.section_space_on_open V).submoduleOf (C.section_space_on_open (U ⊓ V))

def bounded_complexity_property_field_extension_valuation_3 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : smooth_proper_integral_curve F), FiniteDimensional F C.triple_from_pair ∧
  (∃ U V, C.degree_d_covering U V) ∧ ∀ U V, C.degree_d_covering U V → FiniteDimensional F (C.hahn_series_homogeneous U V) ∧ finrank F (C.hahn_series_homogeneous U V) = C.genus_2

def pair_property_adjoin_ratios : Prop := ∀ (F : Type) [Field F] (C C' : smooth_proper_integral_curve F),
  C.is_isomorphic C' ↔ Nonempty (C.field ≃ₐ[F] C'.field)

open NumberField IsDedekindDomain

def bounded_sections_by_function (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : smooth_proper_integral_curve F), 2 ≤ C.genus_2 →
  ENat.card C.pointed_stalk_hom ≤ G (C.genus_2 + finrank ℚ F)

def good_outside_finset {F : Type} [Field F] [NumberField F] (C : smooth_proper_integral_curve F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.has_smooth_proper_model (l.valuation F).valuationSubring

def finite_classification : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
  2 ≤ g → ∃ (n : ℕ) (C : Fin n → smooth_proper_integral_curve F), ∀ C' : smooth_proper_integral_curve F, C'.genus_2 = g → C'.good_outside_finset S →
    ∃ i, C'.is_isomorphic (C i)

def graded_index_type : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (C : smooth_proper_integral_curve F) (S : Finset (HeightOneSpectrum (𝓞 F))), C.genus_2 = g ∧ Nonempty C.pointed_stalk_hom ∧ C.good_outside_finset S

end smooth_proper_integral_curve
end bounded_height_framework
