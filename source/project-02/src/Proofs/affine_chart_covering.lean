import Proofs.cone_existence_chain

noncomputable section

open CategoryTheory AlgebraicGeometry bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def affine_chart_covering_condition (Y : auxiliary_polynomial_system_height_bound_transcendence k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (ι : ∀ b, Spec (CommRingCat.of (Y.local_deriv_bound b)) ⟶ X) : Prop :=
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.local_deriv_bound b))) ∧
    Spec.map (CommRingCat.ofHom (Y.local_deriv_bound b).val.toRingHom) ≫ ι b = η) ∧
  (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.local_deriv_bound b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.local_deriv_bound b) ∉ q.asIdeal

theorem affine_chart_covering_iff {Y : auxiliary_polynomial_system_height_bound_transcendence k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} : chart_cover_condition Y f η ↔ ∃ ι, affine_chart_covering_condition Y f η ι := Iff.rfl

variable (K) in
abbrev closed_point_of_field : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K

def specializes_from_closed_point {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) : Prop :=
  ∀ x : X, η.base (closed_point_of_field K) ⤳ x

theorem unit_in_prime_complement {A : Subalgebra k K} (q : PrimeSpectrum A) (s : q.asIdeal.primeCompl) :
    IsUnit (A.val.toRingHom s) := by
  refine isUnit_iff_ne_zero.mpr fun h => s.2 ?_
  have : (s : A) = 0 := Subtype.ext h
  rw [this]
  exact q.asIdeal.zero_mem

def localization_at_prime_to_field (A : Subalgebra k K) (q : PrimeSpectrum A) : Localization.AtPrime q.asIdeal →+* K :=
  IsLocalization.lift (M := q.asIdeal.primeCompl) (g := A.val.toRingHom) (unit_in_prime_complement q)

def localization_at_closed_point_to_field : Localization.AtPrime (closed_point_of_field K).asIdeal →+* K :=
  IsLocalization.lift (M := (closed_point_of_field K).asIdeal.primeCompl) (g := RingHom.id K) fun s =>
    isUnit_iff_ne_zero.mpr fun h => s.2 (by
      have h' : (s : K) = 0 := h
      simp only [h']
      exact Ideal.zero_mem _)

def stalk_to_field_map {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : specializes_from_closed_point η) (x : X) :
    X.presheaf.stalk x →+* K :=
  localization_at_closed_point_to_field.comp ((X.presheaf.stalkSpecializes (hη x)) ≫ η.stalkMap (closed_point_of_field K) ≫
    (Spec.stalkIso _ _).hom).hom

def stalk_ideal {X : Scheme.{0}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  Ideal.span {r | ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Γ(X, U.1)), a ∈ I.ideal U ∧
    (X.presheaf.germ U.1 x hx).hom a = r}

theorem localization_lift_respects_algebra_map (A : Subalgebra k K) (q : PrimeSpectrum A) (a : A) :
    localization_at_prime_to_field A q (algebraMap A _ a) = a :=
  IsLocalization.lift_eq _ _

end bounded_height_framework.main_multivariable_approximation.cone_bound_implication_chain.kaehler_differential_smoothness
