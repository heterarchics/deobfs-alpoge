module
public import Mathlib

@[expose] public section

namespace bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous

def integral_dependent_mod_radical {A : Type*} [CommRing A] (J : Ideal A) (x : A) : Prop :=
  ∃ p : Polynomial A, p.Monic ∧ (∀ i, p.coeff i ∈ J ^ (p.natDegree - i)) ∧ p.eval x = 0

def integral_dep_implies_radical_claim : Prop :=
  ∀ (A : Type) [CommRing A] (J : Ideal A) (x : A), integral_dependent_mod_radical J x → x ∈ J.radical

def localization_surjectivity_from_radical_condition : Prop :=
  ∀ (A : Type) [CommRing A] {ι φ σ : Type} (θ : ι → A) (W : φ → A) (χ : σ → A) (e : ℕ)
    (ch : A), ch ∈ Ideal.span (Set.range χ) → (∀ s, χ s ∈ Ideal.span (Set.range θ)) →
    (∀ s a, χ s * θ a ^ e ∈ (Ideal.span (Set.range W)).radical) →
    Ideal.span (Set.range fun f => algebraMap A (Localization.Away ch) (W f)) = ⊤

def localization_surjectivity_from_integral_dep_integral_closure_weighted_homogeneous_3 : Prop :=
  ∀ (A : Type) [CommRing A] {ι φ σ : Type} (θ : ι → A) (W : φ → A) (χ : σ → A) (e : ℕ)
    (ch : A), ch ∈ Ideal.span (Set.range χ) → (∀ s, χ s ∈ Ideal.span (Set.range θ)) →
    (∀ s a, integral_dependent_mod_radical (Ideal.span (Set.range W)) (χ s * θ a ^ e)) →
    Ideal.span (Set.range fun f => algebraMap A (Localization.Away ch) (W f)) = ⊤

end bounded_height_framework_2.gaussian_theta_transformations.integral_closure_weighted_homogeneous
