import Mathlib

noncomputable section

open MvPolynomial NumberField IsDedekindDomain

namespace derivation_frame_existence

def nondegenerate_polynomial {A : Type} [CommRing A] {n : ℕ} (F : MvPolynomial (Fin n) A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin n → k), eval₂ φ x F = 0 → (∀ i, eval₂ φ x (pderiv i F) = 0) → x = 0

def subst {A : Type} [CommRing A] {n : ℕ} (g : Matrix (Fin n) (Fin n) A) (F : MvPolynomial (Fin n) A) :
    MvPolynomial (Fin n) A := aeval (fun i => ∑ j, C (g i j) * X j) F

def finite_witness_bounded_limit : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (K : Type) [Field K] [NumberField K]
  (S : Set (HeightOneSpectrum (𝓞 K))), S.Finite → ∃ T : Set (MvPolynomial (Fin n) (S.integer K)), T.Finite ∧
    ∀ F : MvPolynomial (Fin n) (S.integer K), F.IsHomogeneous d → nondegenerate_polynomial F →
      ∃ F₀ ∈ T, ∃ g : GL (Fin n) (S.integer K), F = subst g.val F₀

def computable_height_bound_exists_computable_height_bounds_4 : Prop := ∀ (n d r : ℕ), 3 ≤ d → ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K],
  Module.finrank ℚ K = r → ∀ (S : Finset (HeightOneSpectrum (𝓞 K)))
    (F : MvPolynomial (Fin n) ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)), F.IsHomogeneous d → nondegenerate_polynomial F →
      ∃ g : GL (Fin n) K, ∀ α, Height.logHeight₁ ((subst g.val (map (algebraMap _ K) F)).coeff α) ≤
        C * (1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|)

def computable_integer_coefficient_bound_exists_computable_height_bounds_4 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∃ c κ : ℕ, ∀ (F : MvPolynomial (Fin n) ℤ) (D : ℤ),
  F.IsHomogeneous d → D ≠ 0 → (∀ i, ∃ N : ℕ, (D : MvPolynomial (Fin n) ℤ) * X i ^ N ∈
    Ideal.span (insert F (Set.range fun j => pderiv j F))) →
    ∃ g : GL (Fin n) ℤ, ∀ α, |(subst g.val F).coeff α| ≤ c * |D| ^ κ

def map_into_cone {n : ℕ} (d : ℕ) (Φ : ℂ → MvPolynomial (Fin n) ℂ) : Prop :=
  (∀ α, DifferentiableOn ℂ (fun t => (Φ t).coeff α) (Metric.ball 0 1)) ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, (Φ t).IsHomogeneous d ∧ nondegenerate_polynomial (Φ t)

inductive chain_of_boxes {n : ℕ} (d : ℕ) (F : MvPolynomial (Fin n) ℂ) : ℝ → MvPolynomial (Fin n) ℂ → Prop
  | refl : chain_of_boxes d F 0 F
  | move (L : ℝ) (G : MvPolynomial (Fin n) ℂ) (g : GL (Fin n) ℂ) : chain_of_boxes d F L G → chain_of_boxes d F L (subst g.val G)
  | step (L : ℝ) (Φ : ℂ → MvPolynomial (Fin n) ℂ) (a : ℂ) : map_into_cone d Φ → ‖a‖ < 1 → chain_of_boxes d F L (Φ 0) →
      chain_of_boxes d F (L + Real.log ((1 + ‖a‖) / (1 - ‖a‖))) (Φ a)

def main_multivariable_approximation : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ F G : MvPolynomial (Fin n) ℂ,
  (∀ ε > (0 : ℝ), ∃ L < ε, chain_of_boxes d F L G) → ∃ g : GL (Fin n) ℂ, G = subst g.val F

end derivation_frame_existence
