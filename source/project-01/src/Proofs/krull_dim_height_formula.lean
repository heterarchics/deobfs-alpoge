module
public import Mathlib

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

def krull_dim_preserved_under_integral_extension_integral_closure_weighted_homogeneous_3 : Prop :=
  ∀ (S R : Type) [CommRing S] [CommRing R] [Algebra S R], Function.Injective (algebraMap S R) →
    Algebra.IsIntegral S R → ringKrullDim R = ringKrullDim S

def krull_dim_hypersurface_in_polynomial_ring : Prop :=
  ∀ (k : Type) [Field k] (d : ℕ) (h : MvPolynomial (Fin d) k), h ≠ 0 → ¬ IsUnit h →
    ringKrullDim (MvPolynomial (Fin d) k ⧸ Ideal.span {h}) + 1 = d

def height_one_formula_for_finite_type_algebra : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    ∃ d : ℕ, ringKrullDim A = d ∧
      ∀ Q : Ideal A, Q.IsPrime → Q.height = 1 → ringKrullDim (A ⧸ Q) + 1 = d

def conjecture_hypersurface_integral_height_one_implies : Prop :=
  krull_dim_hypersurface_in_polynomial_ring → krull_dim_preserved_under_integral_extension_integral_closure_weighted_homogeneous_3 → height_one_formula_for_finite_type_algebra

def height_bound_from_codimension_two : Prop :=
  ∀ (k S R : Type) [Field k] [CommRing S] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra S R] [Algebra.IsIntegral S R] (I : Ideal S),
    Function.Injective (algebraMap S R) → I ≠ ⊥ → ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S →
    ∀ Q : Ideal R, Q.IsPrime → I.map (algebraMap S R) ≤ Q → 2 ≤ Q.height

def conjecture_height_one_integral_height_bound_implies : Prop :=
  height_one_formula_for_finite_type_algebra → krull_dim_preserved_under_integral_extension_integral_closure_weighted_homogeneous_3 → height_bound_from_codimension_two

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
