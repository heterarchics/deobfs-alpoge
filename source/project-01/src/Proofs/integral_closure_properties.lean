module
public import Mathlib

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

def integral_closure_finite_module_integral_closure_weighted_homogeneous : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L)

def integral_closure_noetherian_integrally_closed_integral_closure_weighted_homogeneous_3 : Prop :=
  ∀ (k S K L : Type) [Field k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) →
      IsNoetherianRing (integralClosure S L) ∧ IsIntegrallyClosed (integralClosure S L) ∧
        IsFractionRing (integralClosure S L) L

def integral_closure_full_properties_integral_closure_weighted_homogeneous_3 : Prop :=
  ∀ (k S K L : Type) [Field k] [CharZero k] [CommRing S] [IsDomain S] [Algebra k S]
    [Algebra.FiniteType k S] [Field K] [Algebra S K] [IsFractionRing S K] [Field L]
    [Algebra S L] [Algebra K L] [IsScalarTower S K L] [FiniteDimensional K L],
    Module.Finite S (integralClosure S L) ∧ IsNoetherianRing (integralClosure S L) ∧
      IsIntegrallyClosed (integralClosure S L) ∧ IsFractionRing (integralClosure S L) L

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
