module
public import Proofs.bounded_integral_presentation

@[expose] public section

noncomputable section
namespace bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def eval_at_derivation {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (H : Polynomial (MvPolynomial (Option σ) ℤ)) : K :=
  H.eval₂ (aeval fun o : Option σ => o.elim ζ t).toRingHom x

abbrev spec {σ : Type} (k : Type) [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ k :=
  (aeval fun o : Option σ => o.elim (C ω) (X : σ → MvPolynomial σ k)).toRingHom

def root_implies_root {K k : Type} [CommRing K] [CommRing k] (ζ : K) (ω : k) : Prop :=
  ∀ r : Polynomial ℤ, Polynomial.aeval ζ r = 0 → Polynomial.aeval ω r = 0

def minimal_polynomial_condition_prime_ideal_localization {K σ : Type} [CommRing K] (ζ : K) (t : σ → K) (x : K)
    (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Prop :=
  W.Monic ∧ 0 < W.natDegree ∧ eval_at_derivation ζ t x W = 0 ∧
    ∀ R : Polynomial (MvPolynomial (Option σ) ℤ), R.natDegree < W.natDegree → eval_at_derivation ζ t x R = 0 →
      ∀ (k : Type) [Field k] (ω : k), root_implies_root ζ ω → R.map (spec k ω) = 0

section Loc
variable {k σ : Type} [Field k]

abbrev away_localization_prime_ideal_localization (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) : Type :=
  Localization.Away (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

abbrev quotient_to_away_prime_ideal_localization (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k) :
    Polynomial (MvPolynomial σ k) →+* away_localization_prime_ideal_localization W den :=
  (algebraMap (Polynomial (MvPolynomial σ k) ⧸ Ideal.span {W}) (away_localization_prime_ideal_localization W den)).comp (Ideal.Quotient.mk _)

def eval_num_over_den {ι : Type} (W : Polynomial (MvPolynomial σ k)) (den : MvPolynomial σ k)
    (num : ι → Polynomial (MvPolynomial σ k)) : MvPolynomial ι k →+* away_localization_prime_ideal_localization W den :=
  eval₂Hom ((quotient_to_away_prime_ideal_localization W den).comp (Polynomial.C.comp C)) fun l =>
    quotient_to_away_prime_ideal_localization W den (num l) * IsLocalization.Away.invSelf (Ideal.Quotient.mk (Ideal.span {W}) (Polynomial.C den))

structure rational_point_structure {ι : Type} (J : Ideal (MvPolynomial ι k)) (base : σ → MvPolynomial ι k) (P : MvPolynomial ι k)
    (den : MvPolynomial σ k) (num : ι → Polynomial (MvPolynomial σ k)) (W : Polynomial (MvPolynomial σ k)) :
    Prop where
  h_eval_in_j : W.eval₂ (aeval base).toRingHom P ∈ J
  num_eval_in_ideal : ∀ l, aeval base den * X l - (num l).eval₂ (aeval base).toRingHom P ∈ J
  eval_zero_2 : ∀ F ∈ J, eval_num_over_den W den num F = 0
  eval_num_den : ∀ j, eval_num_over_den W den num (base j) = quotient_to_away_prime_ideal_localization W den (Polynomial.C (X j))
  eval_eq_4 : eval_num_over_den W den num P = quotient_to_away_prime_ideal_localization W den Polynomial.X

end Loc
end bounded_height_framework.bounded_integral_presentation.prime_ideal_localization
